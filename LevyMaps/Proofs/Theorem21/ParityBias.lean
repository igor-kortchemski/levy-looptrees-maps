module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Theorem21.BridgeEnergy
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The energy and the parity bias of the rows
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}
  {N : ℕ → ℕ} {ν : ∀ j : ℕ, ProbabilityMeasure (Fin (N j + 1) → ℕ)} {r : ℕ → ℝ}


private def parityBiasHalf : I := ⟨1 / 2, by norm_num, by norm_num⟩

private lemma parityBias_continuousAt_of_leftLim_eq {T : ℝ} (f : D T ℝ)
    {t : Set.Icc (0 : ℝ) T} (h : Function.leftLim f t = f t) : ContinuousAt f t := by
  rw [continuousAt_iff_continuous_left'_right']
  refine ⟨?_, (isCadlag f).isRightContinuous t⟩
  have hlim := (isCadlag f).tendsto_nhdsLT_leftLim t
  rw [h] at hlim
  exact hlim

private lemma parityBias_leftLim_restrict_top {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (f : D 1 ℝ) :
    Function.leftLim (BGW.Skorokhod.restrict ha1.le f)
      (⟨a, ha0.le, le_rfl⟩ : Set.Icc (0 : ℝ) a) =
      Function.leftLim f ⟨a, ha0.le, ha1.le⟩ := by
  let top : Set.Icc (0 : ℝ) a := ⟨a, ha0.le, le_rfl⟩
  have hne : (𝓝[<] top).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨⟨0, le_rfl, ha0.le⟩, by
      change (0 : ℝ) < a
      exact ha0⟩
  apply leftLim_eq_of_tendsto
  let inc : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) 1 := fun u =>
    ⟨u.1, u.2.1, u.2.2.trans ha1.le⟩
  have hinc_cont : Continuous inc :=
    Continuous.subtype_mk continuous_subtype_val (fun u => ⟨u.2.1, u.2.2.trans ha1.le⟩)
  have hinc_tend : Tendsto inc (𝓝[<] top) (𝓝[<] (inc top)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (hinc_cont.continuousAt (x := top)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact Subtype.coe_lt_coe.mpr hu
  have hinc_top : inc top = ⟨a, ha0.le, ha1.le⟩ := rfl
  rw [hinc_top] at hinc_tend
  have hf : Tendsto f (𝓝[<] (⟨a, ha0.le, ha1.le⟩ : Set.Icc (0 : ℝ) 1))
      (𝓝 (Function.leftLim f ⟨a, ha0.le, ha1.le⟩)) :=
    (isCadlag f).tendsto_nhdsLT_leftLim _
  have hcomp := hf.comp hinc_tend
  change Tendsto (fun u : Set.Icc (0 : ℝ) a => f (inc u)) (𝓝[<] top)
    (𝓝 (Function.leftLim f ⟨a, ha0.le, ha1.le⟩))
  exact hcomp

/-- A Lévy process is almost surely continuous at each fixed time on each restricted path. -/
private lemma parityBias_ae_leftLim_restrict_eq (hX : IsLevyProcess T X P) (U : ℝ≥0)
    (t : Set.Icc (0 : ℝ) (U : ℝ)) :
    ∀ᵐ ω ∂P, Function.leftLim (DLoc.restrict U (X ω)) t = DLoc.restrict U (X ω) t := by
  by_cases ht0 : (t : ℝ) = 0
  · have htbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      simpa [ht0] using u.property.1
    exact Eventually.of_forall fun ω => leftLim_eq_of_isBot htbot
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht0)
    let d : ℕ → ℝ := fun n => (t : ℝ) / (n + 1)
    have hdpos (n : ℕ) : 0 < d n := by
      dsimp [d]
      positivity
    let r : ℕ → Set.Icc (0 : ℝ) (U : ℝ) := fun n =>
      ⟨(t : ℝ) - d n, by
        constructor
        · have hden : 1 ≤ (n + 1 : ℝ) := by norm_cast; omega
          have hdle : d n ≤ (t : ℝ) := by
            dsimp [d]
            exact div_le_self t.property.1 hden
          linarith
        · exact (sub_le_self _ (hdpos n).le).trans t.property.2⟩
    let dNN : ℕ → ℝ≥0 := fun n => ⟨d n, (hdpos n).le⟩
    let rNN : ℕ → ℝ≥0 := fun n => ⟨r n, (r n).2.1⟩
    let tNN : ℝ≥0 := ⟨t, t.2.1⟩
    have hd : Tendsto d atTop (𝓝 0) := by
      simpa [d, div_eq_mul_inv, mul_comm] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
    have hdNN : Tendsto dNN atTop (𝓝 0) := tendsto_subtype_rng.mpr hd
    have hdNNpos (n : ℕ) : 0 < dNN n := hdpos n
    have hrd (n : ℕ) : rNN n + dNN n = tNN := by
      apply Subtype.ext
      change (t : ℝ) - d n + d n = (t : ℝ)
      ring
    have hrlt (n : ℕ) : r n < t := by
      apply Subtype.coe_lt_coe.mpr
      exact sub_lt_self _ (hdpos n)
    have hrval : Tendsto (fun n => (r n : ℝ)) atTop (𝓝 (t : ℝ)) := by
      have h := (tendsto_const_nhds (x := (t : ℝ)) (f := atTop (α := ℕ))).sub hd
      simpa [r] using h
    have hrWithin : Tendsto r atTop (𝓝[<] t) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_subtype_rng.mpr hrval, Eventually.of_forall hrlt⟩
    let Z : ℕ → Ω → ℝ := fun n ω => DLoc.eval (dNN n) (X ω)
    have hZmeas (n : ℕ) : Measurable (Z n) := (DLoc.measurable_eval _).comp hX.measurable
    have hZae : ∀ᵐ ω ∂P, Tendsto (fun n => Z n ω) atTop (𝓝 0) := by
      filter_upwards [hX.start] with ω hω
      have hdWithin : Tendsto dNN atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hdNN, Eventually.of_forall hdNNpos⟩
      have hlim := ((X ω).2.isRightContinuous 0).tendsto.comp hdWithin
      change Tendsto (fun n => DLoc.eval (dNN n) (X ω)) atTop (𝓝 0)
      have hlim' : Tendsto (fun n => DLoc.eval (dNN n) (X ω)) atTop
          (𝓝 (DLoc.eval 0 (X ω))) := hlim
      simpa only [Z, hω] using hlim'
    have hZzero : TendstoInMeasure P Z atTop (fun _ => 0) :=
      tendstoInMeasure_of_tendsto_ae (fun n => (hZmeas n).aestronglyMeasurable) hZae
    let Y : ℕ → Ω → ℝ := fun n ω =>
      DLoc.eval tNN (X ω) - DLoc.eval (rNN n) (X ω)
    have hYmeas (n : ℕ) : Measurable (Y n) :=
      ((DLoc.measurable_eval _).comp hX.measurable).sub
        ((DLoc.measurable_eval _).comp hX.measurable)
    have hYmap (n : ℕ) : P.map (Y n) = P.map (Z n) := by
      simpa only [Y, Z, hrd n] using (hX.stationary (rNN n) (dNN n)).map_eq
    have hYzero : TendstoInMeasure P Y atTop (fun _ => 0) := by
      intro ε hε
      have hA : MeasurableSet {x : ℝ | ε ≤ edist x 0} :=
        measurableSet_Ici.preimage (measurable_id.edist measurable_const)
      have hEq (n : ℕ) : P {ω | ε ≤ edist (Y n ω) 0} = P {ω | ε ≤ edist (Z n ω) 0} := by
        calc
          P {ω | ε ≤ edist (Y n ω) 0} = (P.map (Y n)) {x | ε ≤ edist x 0} := by
            rw [Measure.map_apply (hYmeas n) hA]
            rfl
          _ = (P.map (Z n)) {x | ε ≤ edist x 0} := by rw [hYmap n]
          _ = P {ω | ε ≤ edist (Z n ω) 0} := by
            rw [Measure.map_apply (hZmeas n) hA]
            rfl
      exact (hZzero ε hε).congr' (Eventually.of_forall fun n => (hEq n).symm)
    have hYlim : TendstoInMeasure P Y atTop (fun ω =>
        DLoc.eval tNN (X ω) - Function.leftLim (DLoc.restrict U (X ω)) t) := by
      apply tendstoInMeasure_of_tendsto_ae (fun n => (hYmeas n).aestronglyMeasurable)
      exact Eventually.of_forall fun ω => tendsto_const_nhds.sub
        (((isCadlag (DLoc.restrict U (X ω))).tendsto_nhdsLT_leftLim t).comp hrWithin)
    have hjump : (fun _ : Ω => (0 : ℝ)) =ᵐ[P] fun ω =>
        DLoc.eval tNN (X ω) - Function.leftLim (DLoc.restrict U (X ω)) t :=
      tendstoInMeasure_ae_unique hYzero hYlim
    filter_upwards [hjump] with ω hω
    change Function.leftLim (DLoc.restrict U (X ω)) t = DLoc.eval tNN (X ω)
    linarith

/-- The value of the bridge at time `1/2` has a density and its evaluation is continuous almost surely. -/
private lemma parityBias_bridgeLaw_eval_absolutelyContinuous (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {a : ℝ≥0} (ha0 : 0 < a) (ha1 : (a : ℝ) < 1) :
    (Q : Measure (D 1 ℝ)).map
      (fun f : D 1 ℝ => f ⟨(a : ℝ), a.2, le_of_lt ha1⟩) ≪ volume := by
  let evalA : D (a : ℝ) ℝ → ℝ := fun g => g ⟨(a : ℝ), a.2, le_rfl⟩
  let restA : D 1 ℝ → D (a : ℝ) ℝ := BGW.Skorokhod.restrict ha1.le
  let w : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
    (transitionDensity X P (1 - a) (-DLoc.eval a (X ω)) / transitionDensity X P 1 0)
  have heval_meas : Measurable evalA :=
    BGW.Skorokhod.measurable_eval ⟨(a : ℝ), a.2, le_rfl⟩
  have hrest_meas : Measurable restA := BGW.Skorokhod.measurable_restrict ha1.le
  have hmap1 : (Q : Measure (D 1 ℝ)).map
        (fun f : D 1 ℝ => f ⟨(a : ℝ), a.2, le_of_lt ha1⟩) =
      ((Q : Measure (D 1 ℝ)).map restA).map evalA := by
    rw [Measure.map_map heval_meas hrest_meas]
    rfl
  rw [hmap1]
  have hQmap : (Q : Measure (D 1 ℝ)).map restA =
      (P.withDensity w).map (fun ω => DLoc.restrict a (X ω)) := by
    simpa only [restA, w] using hQ.prefix_law a ha1 ha0
  rw [hQmap]
  have hmap2 : ((P.withDensity w).map (fun ω => DLoc.restrict a (X ω))).map evalA =
      (P.withDensity w).map (fun ω => DLoc.eval a (X ω)) := by
    change ((P.withDensity w).map (DLoc.restrict a ∘ X)).map evalA =
      (P.withDensity w).map (fun ω => DLoc.eval a (X ω))
    rw [Measure.map_map heval_meas ((DLoc.measurable_restrict a).comp hX.measurable)]
    rfl
  rw [hmap2]
  have hac1 : (P.withDensity w).map (fun ω : Ω => DLoc.eval a (X ω)) ≪
      P.map (fun ω : Ω => DLoc.eval a (X ω)) :=
    (withDensity_absolutelyContinuous P w).map
      ((DLoc.measurable_eval a).comp hX.measurable)
  have hac2 : P.map (fun ω : Ω => DLoc.eval a (X ω)) ≪ volume := by
    rw [map_eval_eq_withDensity hX hint ha0]
    exact withDensity_absolutelyContinuous _ _
  exact hac1.trans hac2

private lemma parityBias_bridgeLaw_ae_continuousAt_half (hX : IsLevyProcess T X P)
    (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      ContinuousAt (fun g : D 1 ℝ => g parityBiasHalf) f := by
  let a : ℝ≥0 := 1 / 2
  have ha0 : 0 < a := by norm_num [a]
  have ha1 : (a : ℝ) < 1 := by norm_num [a]
  let restA : D 1 ℝ → D (a : ℝ) ℝ := BGW.Skorokhod.restrict ha1.le
  let topA : Set.Icc (0 : ℝ) (a : ℝ) := ⟨(a : ℝ), a.2, le_rfl⟩
  let BadA : Set (D (a : ℝ) ℝ) :=
    {g | Function.leftLim g topA ≠ g topA}
  have hBad : MeasurableSet BadA := by
    have h1 : Measurable (fun g : D (a : ℝ) ℝ => Function.leftLim g topA) :=
      BGW.Skorokhod.measurable_leftLim_eval topA
    have h2 : Measurable (fun g : D (a : ℝ) ℝ => g topA) :=
      BGW.Skorokhod.measurable_eval topA
    exact (measurableSet_eq_fun h1 h2).compl
  have hpre : P ((fun ω => DLoc.restrict a (X ω)) ⁻¹' BadA) = 0 := by
    have haeX := parityBias_ae_leftLim_restrict_eq hX a topA
    simpa only [BadA, Set.preimage, Set.mem_ofPred_eq, ne_eq] using ae_iff.mp haeX
  have hQpre : (Q : Measure (D 1 ℝ)) (restA ⁻¹' BadA) = 0 := by
    let w : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal
      (transitionDensity X P (1 - a) (-DLoc.eval a (X ω)) / transitionDensity X P 1 0)
    have hQmap : (Q : Measure (D 1 ℝ)).map restA =
        (P.withDensity w).map (fun ω => DLoc.restrict a (X ω)) := by
      simpa only [restA, w] using hQ.prefix_law a ha1 ha0
    rw [← Measure.map_apply (BGW.Skorokhod.measurable_restrict ha1.le) hBad, hQmap]
    have hmeas_rest : Measurable (fun ω : Ω => DLoc.restrict a (X ω)) :=
      (DLoc.measurable_restrict a).comp hX.measurable
    rw [Measure.map_apply hmeas_rest hBad]
    exact withDensity_absolutelyContinuous P w hpre
  have haeQ : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), restA f ∉ BadA := by
    rw [ae_iff]
    convert hQpre using 2
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_not]
  filter_upwards [haeQ] with f hf
  have hrest_top : restA f topA = f parityBiasHalf := rfl
  have hleft : Function.leftLim (restA f) topA = Function.leftLim f parityBiasHalf := by
    have ha0R : (0 : ℝ) < (a : ℝ) := by norm_num [a]
    have h := parityBias_leftLim_restrict_top ha0R ha1 f
    convert h using 2
    apply Subtype.ext
    norm_num [parityBiasHalf, a]
  have hleftEq : Function.leftLim f parityBiasHalf = f parityBiasHalf := by
    have hgood : Function.leftLim (restA f) topA = restA f topA := by
      by_contra hne
      exact hf hne
    rw [hleft, hrest_top] at hgood
    exact hgood
  have hcont : ContinuousAt (f : I → ℝ) parityBiasHalf :=
    parityBias_continuousAt_of_leftLim_eq f hleftEq
  exact BGW.Skorokhod.continuousAt_eval hcont

private lemma parityBias_exists_small_bridge_eval_bound (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      (Q : Measure (D 1 ℝ)) {f : D 1 ℝ | |f parityBiasHalf| ≤ δ} ≤ ENNReal.ofReal ε := by
  classical
  have hac : (Q : Measure (D 1 ℝ)).map (fun f : D 1 ℝ => f parityBiasHalf) ≪ volume := by
    have h := parityBias_bridgeLaw_eval_absolutelyContinuous hX hint hQ
      (a := 1 / 2) (by norm_num) (by norm_num)
    convert h using 2
    ext f
    congr 1
  let μ : Measure (D 1 ℝ) := (Q : Measure (D 1 ℝ))
  let s : ℕ → Set (D 1 ℝ) := fun n => {f | |f parityBiasHalf| ≤ 1 / ((n : ℝ) + 1)}
  have hmeas_eval : Measurable (fun f : D 1 ℝ => f parityBiasHalf) :=
    BGW.Skorokhod.measurable_eval parityBiasHalf
  have hmeas_s : ∀ n, MeasurableSet (s n) := by
    intro n
    have hset : s n = (fun f : D 1 ℝ => f parityBiasHalf) ⁻¹'
        Set.Icc (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) := by
      ext f
      simp only [s, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, abs_le]
    rw [hset]
    exact hmeas_eval measurableSet_Icc
  have hanti : Antitone s := by
    intro n m hnm f hf
    simp only [s, Set.mem_ofPred_eq] at hf ⊢
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
      apply one_div_le_one_div_of_le hnpos
      have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
      linarith
    exact hf.trans hle
  have hzero' : μ {f : D 1 ℝ | f parityBiasHalf = 0} = 0 := by
    have hmap := Measure.map_apply hmeas_eval (measurableSet_singleton (0 : ℝ)) (μ := μ)
    have hν0 : (μ.map (fun f : D 1 ℝ => f parityBiasHalf)) {0} = 0 := by
      apply hac
      simp
    change μ ((fun f : D 1 ℝ => f parityBiasHalf) ⁻¹' {0}) = 0
    rw [← hmap]
    exact hν0
  have hzero : μ (⋂ n, s n) = 0 := by
    have hsub : (⋂ n, s n) ⊆ {f : D 1 ℝ | f parityBiasHalf = 0} := by
      intro f hf
      simp only [Set.mem_iInter, s, Set.mem_ofPred_eq] at hf
      have hle : ∀ n : ℕ, |f parityBiasHalf| ≤ 1 / ((n : ℝ) + 1) := hf
      have habs0 : |f parityBiasHalf| ≤ 0 := by
        apply le_of_forall_pos_le_add
        intro ε' hε'
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε'
        have hden : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle' : 1 / ((n : ℝ) + 1) ≤ 0 + ε' := by linarith
        exact (hle n).trans hle'
      exact abs_nonpos_iff.mp habs0
    apply le_antisymm
    · rw [← hzero']
      exact measure_mono hsub
    · exact bot_le
  have hlim : Tendsto (fun n => μ (s n)) atTop (𝓝 0) := by
    have hfin : ∃ i, μ (s i) ≠ ∞ := by
      refine ⟨0, ?_⟩
      have hle1 : μ (s 0) ≤ 1 := by
        calc μ (s 0) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
          _ = 1 := by simp [μ]
      exact ne_of_lt (lt_of_le_of_lt hle1 ENNReal.one_lt_top)
    have ht := tendsto_measure_iInter_atTop (μ := μ) (s := s)
      (fun n => (hmeas_s n).nullMeasurableSet) hanti hfin
    simpa only [hzero, Function.comp_def] using ht
  have hev : ∀ᶠ n in atTop, μ (s n) < ENNReal.ofReal ε :=
    hlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨n, hn⟩ := hev.exists
  refine ⟨1 / ((n : ℝ) + 1), by positivity, ?_⟩
  simpa only [s, μ] using hn.le


private lemma parityBias_smallDegreeEnergy_sup_eq_sum {m : ℕ} (x : Fin m → ℕ) :
    smallDegreeEnergy (Finset.univ.sup x) x =
      ∑ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1) := by
  unfold smallDegreeEnergy
  have hfilter : Finset.univ.filter (fun i : Fin m => x i ≤ Finset.univ.sup x) =
      Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun _ => trivial, fun _ => Finset.le_sup (f := x) (Finset.mem_univ i)⟩
  rw [hfilter]

private lemma parityBias_smallDegreeEnergy_sup_eq_energy {n : ℕ} {r : ℝ} (hr : r ≠ 0)
    (x : Fin (n + 1) → ℕ) (hsum : ∑ i, x i = n) :
    smallDegreeEnergy (Finset.univ.sup x) x =
      r ^ 2 * (∑ i, (((x i : ℝ) - 1) / r) ^ 2) - 1 := by
  rw [parityBias_smallDegreeEnergy_sup_eq_sum]
  have hsumR : (∑ i : Fin (n + 1), (x i : ℝ)) = (n : ℝ) := by exact_mod_cast hsum
  have hcard : (∑ _i : Fin (n + 1), (1 : ℝ)) = (n : ℝ) + 1 := by simp
  have hlin : (∑ i : Fin (n + 1), ((x i : ℝ) - 1)) = -1 := by
    rw [Finset.sum_sub_distrib, hsumR, hcard]
    norm_num
  have hprod : (∑ i : Fin (n + 1), (x i : ℝ) * ((x i : ℝ) - 1)) =
      (∑ i : Fin (n + 1), ((x i : ℝ) - 1) ^ 2) +
        (∑ i : Fin (n + 1), ((x i : ℝ) - 1)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsq : r ^ 2 * (∑ i : Fin (n + 1), (((x i : ℝ) - 1) / r) ^ 2) =
      ∑ i : Fin (n + 1), ((x i : ℝ) - 1) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hr]
  rw [hprod, hlin, hsq]
  ring

private lemma parityBias_bridgePath_half_eq_sum (n : ℕ) (r : ℝ)
    (x : Fin (n + 1) → ℕ) (p : Equiv.Perm (Fin (n + 1))) :
    bridgePath n r (fun i => ((x ∘ p) i : ℤ) - 1) parityBiasHalf =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
          (i : ℕ) < ⌊(n : ℝ) * (1 / 2 : ℝ)⌋₊), ((x (p i) : ℝ) - 1)) / r := by
  unfold bridgePath
  simp only [BGW.Skorokhod.coe_mk, Int.cast_sum, parityBiasHalf]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Function.comp, Int.cast_sub, Int.cast_natCast, Int.cast_one]

private def parityBias_swapPerm {m : ℕ} (i l : Fin m) :
    Equiv.Perm (Equiv.Perm (Fin m)) where
  toFun p := (Equiv.swap i l).trans p
  invFun p := (Equiv.swap i l).trans p
  left_inv p := by ext u; simp
  right_inv p := by ext u; simp

private lemma parityBias_sum_perm_prefix_sq_le {m k : ℕ} (hm : 2 ≤ m) (hk : k < m)
    (v : Fin m → ℝ) :
    (∑ p : Equiv.Perm (Fin m),
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), v (p i)) ^ 2)
      ≤ (Fintype.card (Equiv.Perm (Fin m)) : ℝ) *
        ((∑ i, v i ^ 2) + (∑ i, v i) ^ 2) := by
  classical
  let M : ℝ := (Fintype.card (Equiv.Perm (Fin m)) : ℝ)
  let Q : ℝ := ∑ i, v i ^ 2
  let A : ℝ := ∑ i, v i
  let R : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (i : ℕ) < k)
  let d : Fin m → ℝ := fun i => ∑ p : Equiv.Perm (Fin m), v (p i) ^ 2
  let c : Fin m → Fin m → ℝ := fun i l => ∑ p : Equiv.Perm (Fin m), v (p i) * v (p l)
  have hMpos : 0 < M := by
    dsimp [M]
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin m)⟩)
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hRcard : R.card = k := by
    dsimp [R]
    rw [show Finset.univ.filter (fun i : Fin m => (i : ℕ) < k) =
        Finset.Iio (⟨k, hk⟩ : Fin m) by
      ext i
      simp [Fin.lt_def]]
    exact Fin.card_Iio _
  have hd_const (i l : Fin m) : d i = d l := by
    dsimp only [d]
    apply Fintype.sum_equiv (parityBias_swapPerm i l)
    intro p
    simp [parityBias_swapPerm]
  have hsum_d : ∑ u : Fin m, d u = M * Q := by
    dsimp only [d, Q, M]
    rw [Finset.sum_comm]
    calc ∑ p : Equiv.Perm (Fin m), ∑ u : Fin m, v (p u) ^ 2
        = ∑ p : Equiv.Perm (Fin m), ∑ i : Fin m, v i ^ 2 := by
          apply Finset.sum_congr rfl
          intro p _
          exact Equiv.sum_comp p (fun i => v i ^ 2)
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ i : Fin m, v i ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hD (i : Fin m) : (m : ℝ) * d i = M * Q := by
    calc (m : ℝ) * d i = ∑ u : Fin m, d u := by
          rw [Finset.sum_congr rfl (fun u _ => hd_const u i), Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = M * Q := hsum_d
  have hV_const (i l : Fin m) :
      (∑ p : Equiv.Perm (Fin m), v (p i)) = ∑ p : Equiv.Perm (Fin m), v (p l) := by
    apply Fintype.sum_equiv (parityBias_swapPerm i l)
    intro p
    simp [parityBias_swapPerm]
  have hsum_V : ∑ u : Fin m, (∑ p : Equiv.Perm (Fin m), v (p u)) = M * A := by
    dsimp only [A, M]
    rw [Finset.sum_comm]
    calc ∑ p : Equiv.Perm (Fin m), ∑ u : Fin m, v (p u)
        = ∑ p : Equiv.Perm (Fin m), ∑ i : Fin m, v i := by
          apply Finset.sum_congr rfl
          intro p _
          exact Equiv.sum_comp p v
      _ = (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * ∑ i : Fin m, v i := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hV (i : Fin m) : (m : ℝ) * (∑ p : Equiv.Perm (Fin m), v (p i)) = M * A := by
    calc (m : ℝ) * (∑ p : Equiv.Perm (Fin m), v (p i)) =
          ∑ u : Fin m, ∑ p : Equiv.Perm (Fin m), v (p u) := by
          rw [Finset.sum_congr rfl (fun u _ => hV_const u i), Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = M * A := hsum_V
  have hc_total (i : Fin m) : ∑ l : Fin m, c i l = A * ∑ p : Equiv.Perm (Fin m), v (p i) := by
    dsimp only [c]
    rw [Finset.sum_comm]
    calc ∑ p : Equiv.Perm (Fin m), ∑ l : Fin m, v (p i) * v (p l)
        = ∑ p : Equiv.Perm (Fin m), v (p i) * A := by
          apply Finset.sum_congr rfl
          intro p _
          rw [← Finset.mul_sum]
          congr 1
          exact Equiv.sum_comp p v
      _ = A * ∑ p : Equiv.Perm (Fin m), v (p i) := by
          rw [← Finset.sum_mul, mul_comm]
  have hc_const (i l u : Fin m) (hli : l ≠ i) (hui : u ≠ i) : c i l = c i u := by
    dsimp only [c]
    apply Fintype.sum_equiv (parityBias_swapPerm l u)
    intro p
    have hswap_i : Equiv.swap l u i = i := Equiv.swap_apply_of_ne_of_ne hli.symm hui.symm
    simp [parityBias_swapPerm, hswap_i]
  have hci_d (i : Fin m) : c i i = d i := by
    dsimp only [c, d]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hc_eq (i l : Fin m) (hli : l ≠ i) :
      (m : ℝ) * ((m : ℝ) - 1) * c i l = M * (A ^ 2 - Q) := by
    let U : Finset (Fin m) := Finset.univ.erase i
    have hUcard_nat : U.card = m - 1 := by
      dsimp [U]
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hUcard : (U.card : ℝ) = (m : ℝ) - 1 := by
      rw [hUcard_nat, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hU_sum : ∑ u ∈ U, c i u = ((m : ℝ) - 1) * c i l := by
      have hconst : ∀ u ∈ U, c i u = c i l := by
        intro u hu
        exact hc_const i u l (Finset.mem_erase.mp hu).1 hli
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hUcard]
    have hsplit : (∑ u ∈ U, c i u) + c i i = ∑ u : Fin m, c i u :=
      Finset.sum_erase_add (s := Finset.univ) (f := c i) (Finset.mem_univ i)
    have hsum_c_m : (m : ℝ) * (∑ u : Fin m, c i u) = M * A ^ 2 := by
      rw [hc_total i]
      calc (m : ℝ) * (A * ∑ p : Equiv.Perm (Fin m), v (p i))
          = A * ((m : ℝ) * (∑ p : Equiv.Perm (Fin m), v (p i))) := by ring
        _ = A * (M * A) := by rw [hV i]
        _ = M * A ^ 2 := by ring
    have hstep : ((m : ℝ) - 1) * c i l + c i i = ∑ u : Fin m, c i u := by
      rw [← hU_sum]
      exact hsplit
    have hstep_m : (m : ℝ) * (((m : ℝ) - 1) * c i l) + (m : ℝ) * c i i =
        (m : ℝ) * (∑ u : Fin m, c i u) := by
      rw [← mul_add, hstep]
    calc (m : ℝ) * ((m : ℝ) - 1) * c i l
        = (m : ℝ) * (((m : ℝ) - 1) * c i l) := by ring
      _ = (m : ℝ) * (∑ u : Fin m, c i u) - (m : ℝ) * c i i := by linarith
      _ = M * A ^ 2 - M * Q := by rw [hsum_c_m, hci_d i, hD i]
      _ = M * (A ^ 2 - Q) := by ring
  have hExpand :
      (∑ p : Equiv.Perm (Fin m),
          (∑ i ∈ R, v (p i)) ^ 2) =
        ∑ i ∈ R, ∑ l ∈ R, c i l := by
    calc ∑ p : Equiv.Perm (Fin m), (∑ i ∈ R, v (p i)) ^ 2
        = ∑ p : Equiv.Perm (Fin m), ∑ i ∈ R, ∑ l ∈ R, v (p i) * v (p l) := by
          apply Finset.sum_congr rfl
          intro p _
          rw [sq, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.mul_sum]
      _ = ∑ i ∈ R, ∑ l ∈ R, ∑ p : Equiv.Perm (Fin m), v (p i) * v (p l) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
      _ = ∑ i ∈ R, ∑ l ∈ R, c i l := rfl
  have hden_pos : (0 : ℝ) < (m : ℝ) * ((m : ℝ) - 1) := mul_pos hmR hm1R
  have hc_val (i l : Fin m) (hli : l ≠ i) :
      c i l = M * (A ^ 2 - Q) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    rw [eq_div_iff hden_pos.ne']
    rw [mul_comm]
    exact hc_eq i l hli
  have hrow (i : Fin m) (hi : i ∈ R) :
      ∑ l ∈ R, c i l = d i +
        ((k : ℝ) - 1) * (M * (A ^ 2 - Q) / ((m : ℝ) * ((m : ℝ) - 1))) := by
    have hErase : (R.erase i).card = k - 1 := by
      rw [Finset.card_erase_of_mem hi, hRcard]
    have hkpos : 1 ≤ k := by
      have hi_lt : (i : ℕ) < k := (Finset.mem_filter.mp hi).2
      omega
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hkpos, Nat.cast_one]
    have hsum_erase : ∑ l ∈ R.erase i, c i l =
        ((k : ℝ) - 1) * (M * (A ^ 2 - Q) / ((m : ℝ) * ((m : ℝ) - 1))) := by
      rw [Finset.sum_congr rfl (fun l hl => hc_val i l (Finset.mem_erase.mp hl).1)]
      rw [Finset.sum_const, hErase, nsmul_eq_mul, hk1]
    have hsplit : c i i + ∑ l ∈ R.erase i, c i l = ∑ l ∈ R, c i l :=
      Finset.add_sum_erase (s := R) (f := c i) hi
    rw [← hsplit, hsum_erase, hci_d i]
  have hFormula :
      (∑ p : Equiv.Perm (Fin m),
          (∑ i ∈ R, v (p i)) ^ 2) =
        (k : ℝ) * (M * Q / (m : ℝ)) +
          (k : ℝ) * ((k : ℝ) - 1) *
            (M * (A ^ 2 - Q) / ((m : ℝ) * ((m : ℝ) - 1))) := by
    rw [hExpand]
    have hd_val (i : Fin m) : d i = M * Q / (m : ℝ) := by
      rw [eq_div_iff hmR.ne']
      rw [mul_comm]
      exact hD i
    calc ∑ i ∈ R, ∑ l ∈ R, c i l
        = ∑ i ∈ R, (d i + ((k : ℝ) - 1) *
            (M * (A ^ 2 - Q) / ((m : ℝ) * ((m : ℝ) - 1)))) := by
          apply Finset.sum_congr rfl
          intro i hi
          exact hrow i hi
      _ = ∑ i ∈ R, d i + ∑ i ∈ R, ((k : ℝ) - 1) *
            (M * (A ^ 2 - Q) / ((m : ℝ) * ((m : ℝ) - 1))) :=
          Finset.sum_add_distrib
      _ = (k : ℝ) * (M * Q / (m : ℝ)) +
            (k : ℝ) * (((k : ℝ) - 1) *
              (M * (A ^ 2 - Q) / ((m : ℝ) * ((m : ℝ) - 1)))) := by
          rw [Finset.sum_congr rfl (fun i _ => hd_val i), Finset.sum_const, Finset.sum_const,
            hRcard, nsmul_eq_mul, nsmul_eq_mul]
      _ = _ := by ring
  have hQ_nonneg : 0 ≤ Q := by
    dsimp only [Q]
    exact Finset.sum_nonneg (fun i _ => sq_nonneg (v i))
  have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk_le_m : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk.le
  have hkm : (k : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmR).mpr hk_le_m
  have hkk_le : (k : ℝ) * ((k : ℝ) - 1) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    have hnat : k * (k - 1) ≤ m * (m - 1) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0]; simp
      · exact Nat.mul_le_mul hk.le (Nat.sub_le_sub_right hk.le 1)
    have hcastk : (k : ℝ) * ((k : ℝ) - 1) = ((k * (k - 1) : ℕ) : ℝ) := by
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · rw [hk0]; simp
      · have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [Nat.cast_mul, hsub]
    have hcastm : (m : ℝ) * ((m : ℝ) - 1) = ((m * (m - 1) : ℕ) : ℝ) := by
      have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [Nat.cast_mul, hsub]
    rw [hcastk, hcastm]
    exact_mod_cast hnat
  have hfrac2_le : (k : ℝ) * ((k : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 1 :=
    (div_le_one hden_pos).mpr hkk_le
  have hfrac2_nonneg : 0 ≤ (k : ℝ) * ((k : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    apply div_nonneg _ hden_pos.le
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0]; simp
    · have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
      nlinarith
  have h1 : (k : ℝ) / (m : ℝ) * Q ≤ Q := by
    calc (k : ℝ) / (m : ℝ) * Q ≤ 1 * Q := mul_le_mul_of_nonneg_right hkm hQ_nonneg
      _ = Q := one_mul Q
  have h2 : (k : ℝ) * ((k : ℝ) - 1) /
        ((m : ℝ) * ((m : ℝ) - 1)) * (A ^ 2 - Q) ≤ A ^ 2 := by
    have hAQ : A ^ 2 - Q ≤ A ^ 2 := by linarith [sq_nonneg A, hQ_nonneg]
    calc (k : ℝ) * ((k : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) * (A ^ 2 - Q)
        ≤ (k : ℝ) * ((k : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) * A ^ 2 :=
          mul_le_mul_of_nonneg_left hAQ hfrac2_nonneg
      _ ≤ 1 * A ^ 2 := mul_le_mul_of_nonneg_right hfrac2_le (sq_nonneg A)
      _ = A ^ 2 := one_mul _
  rw [hFormula]
  have hFormula2 : (k : ℝ) * (M * Q / (m : ℝ)) +
      (k : ℝ) * ((k : ℝ) - 1) * (M * (A ^ 2 - Q) / ((m : ℝ) * ((m : ℝ) - 1))) =
      M * ((k : ℝ) / (m : ℝ) * Q +
        (k : ℝ) * ((k : ℝ) - 1) / ((m : ℝ) * ((m : ℝ) - 1)) * (A ^ 2 - Q)) := by
    field_simp [hmR.ne', hm1R.ne']
  rw [hFormula2]
  apply mul_le_mul_of_nonneg_left _ hMpos.le
  linarith

private lemma parityBias_sum_perm_bridgeHalf_sq_le {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    (x : Fin (n + 1) → ℕ) (hsum : ∑ i, x i = n) :
    (∑ p : Equiv.Perm (Fin (n + 1)),
        (bridgePath n r (fun i => ((x ∘ p) i : ℤ) - 1) parityBiasHalf) ^ 2)
      ≤ (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) *
          ((∑ i, (((x i : ℝ) - 1) / r) ^ 2) + 1 / r ^ 2) := by
  classical
  let v : Fin (n + 1) → ℝ := fun i => (x i : ℝ) - 1
  let k : ℕ := ⌊(n : ℝ) * (1 / 2 : ℝ)⌋₊
  have hm : 2 ≤ n + 1 := by omega
  have hk : k < n + 1 := by
    have h1 : (k : ℝ) ≤ (n : ℝ) * (1 / 2) := Nat.floor_le (by positivity)
    have h2 : (n : ℝ) * (1 / 2) < (n : ℝ) + 1 := by
      have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have : (k : ℝ) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hbound := parityBias_sum_perm_prefix_sq_le (m := n + 1) (k := k) hm hk v
  have hQv : (∑ i : Fin (n + 1), v i ^ 2) =
      r ^ 2 * (∑ i : Fin (n + 1), (((x i : ℝ) - 1) / r) ^ 2) := by
    dsimp only [v]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hr.ne']
  have hAv : (∑ i : Fin (n + 1), v i) = -1 := by
    dsimp only [v]
    rw [Finset.sum_sub_distrib]
    have hsumR : (∑ i : Fin (n + 1), (x i : ℝ)) = (n : ℝ) := by exact_mod_cast hsum
    have hcard : (∑ _i : Fin (n + 1), (1 : ℝ)) = (n : ℝ) + 1 := by simp
    rw [hsumR, hcard]
    norm_num
  have hpath (p : Equiv.Perm (Fin (n + 1))) :
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k), v (p i)) =
        r * bridgePath n r (fun i => ((x ∘ p) i : ℤ) - 1) parityBiasHalf := by
    rw [parityBias_bridgePath_half_eq_sum n r x p]
    dsimp only [v, k]
    field_simp [hr.ne']
  have hsq : ∀ p : Equiv.Perm (Fin (n + 1)),
      (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k), v (p i)) ^ 2 =
        r ^ 2 * (bridgePath n r (fun i => ((x ∘ p) i : ℤ) - 1) parityBiasHalf) ^ 2 := by
    intro p
    rw [hpath p]
    ring
  have hsum_sq :
      (∑ p : Equiv.Perm (Fin (n + 1)),
        (bridgePath n r (fun i => ((x ∘ p) i : ℤ) - 1) parityBiasHalf) ^ 2) =
      (1 / r ^ 2) * (∑ p : Equiv.Perm (Fin (n + 1)),
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k), v (p i)) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [hsq p]
    field_simp [hr.ne']
  rw [hsum_sq]
  have hstep : (1 / r ^ 2) * (∑ p : Equiv.Perm (Fin (n + 1)),
        (∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => (i : ℕ) < k), v (p i)) ^ 2)
      ≤ (1 / r ^ 2) * ((Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) *
          ((∑ i, v i ^ 2) + (∑ i, v i) ^ 2)) :=
    mul_le_mul_of_nonneg_left hbound (by positivity)
  refine hstep.trans_eq ?_
  rw [hQv, hAv]
  field_simp [hr.ne']

private lemma parityBias_perm_majority_of_energy_le {n : ℕ} (hn : 1 ≤ n) {r δ c' : ℝ}
    (hr : 0 < r) (hδ : 0 < δ) (hc' : c' = δ ^ 2 / 4) (hrinv : 1 / r ^ 2 ≤ c')
    (x : Fin (n + 1) → ℕ) (hsum : ∑ i, x i = n)
    (hE : ∑ i, (((x i : ℝ) - 1) / r) ^ 2 ≤ c') :
    (1 / 2 : ℝ) * (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ) ≤
      ∑ p : Equiv.Perm (Fin (n + 1)),
        if |bridgePath n r (fun i => ((x ∘ p) i : ℤ) - 1) parityBiasHalf| ≤ δ
          then (1 : ℝ) else 0 := by
  classical
  let Y : Equiv.Perm (Fin (n + 1)) → ℝ := fun p =>
    bridgePath n r (fun i => ((x ∘ p) i : ℤ) - 1) parityBiasHalf
  let M : ℝ := (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)
  let Good : Finset (Equiv.Perm (Fin (n + 1))) :=
    Finset.univ.filter (fun p => |Y p| ≤ δ)
  let Bad : Finset (Equiv.Perm (Fin (n + 1))) :=
    Finset.univ.filter (fun p => ¬ |Y p| ≤ δ)
  have hsum_ite : (∑ p : Equiv.Perm (Fin (n + 1)),
        if |Y p| ≤ δ then (1 : ℝ) else 0) = (Good.card : ℝ) := by
    dsimp only [Good]
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsum_ite]
  by_contra hlt
  have hlt' : (Good.card : ℝ) < (1 / 2 : ℝ) * M := not_le.mp hlt
  have hpartition : Good.card + Bad.card = Fintype.card (Equiv.Perm (Fin (n + 1))) := by
    dsimp only [Good, Bad]
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hcardBad : (1 / 2 : ℝ) * M < (Bad.card : ℝ) := by
    have hpc : (Good.card : ℝ) + (Bad.card : ℝ) = M := by
      have := congrArg (fun k : ℕ => (k : ℝ)) hpartition
      push_cast at this
      simpa only [M] using this
    linarith [hlt', hpc]
  have hBad_lower : (1 / 2 : ℝ) * M * δ ^ 2 < ∑ p ∈ Bad, (Y p) ^ 2 := by
    calc (1 / 2 : ℝ) * M * δ ^ 2 < (Bad.card : ℝ) * δ ^ 2 :=
          mul_lt_mul_of_pos_right hcardBad (sq_pos_of_pos hδ)
      _ = ∑ p ∈ Bad, δ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ Bad, (Y p) ^ 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hgt : δ < |Y p| := lt_of_not_ge (Finset.mem_filter.mp hp).2
          have hsq : δ ^ 2 < |Y p| ^ 2 := pow_lt_pow_left₀ hgt hδ.le (by norm_num)
          simpa only [sq_abs] using hsq.le
  have hBad_upper : ∑ p ∈ Bad, (Y p) ^ 2 ≤ (1 / 2 : ℝ) * M * δ ^ 2 := by
    have hle : ∑ p ∈ Bad, (Y p) ^ 2 ≤ ∑ p : Equiv.Perm (Fin (n + 1)), (Y p) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun p _ _ => sq_nonneg (Y p))
    have hSq := parityBias_sum_perm_bridgeHalf_sq_le hn hr x hsum
    have hE_le : (∑ i, (((x i : ℝ) - 1) / r) ^ 2) + 1 / r ^ 2 ≤ δ ^ 2 / 2 := by
      linarith
    calc ∑ p ∈ Bad, (Y p) ^ 2
        ≤ ∑ p : Equiv.Perm (Fin (n + 1)), (Y p) ^ 2 := hle
      _ ≤ M * ((∑ i, (((x i : ℝ) - 1) / r) ^ 2) + 1 / r ^ 2) := hSq
      _ ≤ M * (δ ^ 2 / 2) := mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = (1 / 2 : ℝ) * M * δ ^ 2 := by ring
  linarith

private lemma parityBias_exchangeable_measure_le {m : ℕ}
    {μ : Measure (Fin m → ℕ)} [IsProbabilityMeasure μ]
    {c : ℝ} {A B : Set (Fin m → ℕ)}
    (hexch : ∀ p : Equiv.Perm (Fin m), μ.map (fun x => x ∘ p) = μ)
    (hpoint : ∀ x ∈ A,
      ENNReal.ofReal c * (Fintype.card (Equiv.Perm (Fin m)) : ENNReal) ≤
        ∑ p : Equiv.Perm (Fin m),
          (if x ∘ p ∈ B then (1 : ENNReal) else 0)) :
    ENNReal.ofReal c * μ A ≤ μ B := by
  classical
  let M : ℕ := Fintype.card (Equiv.Perm (Fin m))
  have hMpos : 0 < M := Fintype.card_pos_iff.mpr ⟨Equiv.refl _⟩
  have hMne0 : (M : ENNReal) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hMpos
  have hMnetop : (M : ENNReal) ≠ ∞ := by simp
  let F : (Fin m → ℕ) → ENNReal := fun x =>
    if x ∈ A then ENNReal.ofReal c * (M : ENNReal) else 0
  let G : (Fin m → ℕ) → ENNReal := fun x =>
    ∑ p : Equiv.Perm (Fin m),
      if x ∘ p ∈ B then (1 : ENNReal) else 0
  have hFG : F ≤ G := by
    intro x
    by_cases hx : x ∈ A
    · simp only [F, G, hx, ite_true]
      exact hpoint x hx
    · simp [F, G, hx]
  have hInt := lintegral_mono (μ := μ) hFG
  have hFint : ∫⁻ x, F x ∂μ = (ENNReal.ofReal c * (M : ENNReal)) * μ A := by
    have hF_eq : F = A.indicator (fun _ => ENNReal.ofReal c * (M : ENNReal)) := by
      funext x
      by_cases hx : x ∈ A <;> simp [F, hx]
    rw [hF_eq, lintegral_indicator_const (MeasurableSet.of_discrete)]
  have hGint : ∫⁻ x, G x ∂μ = (M : ENNReal) * μ B := by
    have hG_eq : G = fun x => ∑ p : Equiv.Perm (Fin m),
        ((fun y : Fin m → ℕ => y ∘ p) ⁻¹' B).indicator (1 : (Fin m → ℕ) → ENNReal) x := by
      funext x
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : x ∘ p ∈ B <;> simp [hp]
    rw [hG_eq, lintegral_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin m)))
      (fun _ _ => Measurable.of_discrete)]
    have hsum : ∀ p : Equiv.Perm (Fin m),
        ∫⁻ x, ((fun y : Fin m → ℕ => y ∘ p) ⁻¹' B).indicator (1 : (Fin m → ℕ) → ENNReal) x ∂μ =
          μ B := by
      intro p
      have hmeas : MeasurableSet ((fun y : Fin m → ℕ => y ∘ p) ⁻¹' B) :=
        MeasurableSet.of_discrete
      rw [lintegral_indicator_one hmeas]
      have hBmeas : MeasurableSet B := MeasurableSet.of_discrete
      have hg : Measurable (fun y : Fin m → ℕ => y ∘ p) := measurable_of_countable _
      calc μ ((fun y : Fin m → ℕ => y ∘ p) ⁻¹' B)
            = (μ.map (fun y : Fin m → ℕ => y ∘ p)) B := by
              rw [Measure.map_apply hg hBmeas]
          _ = μ B := by rw [hexch p]
    simp_rw [hsum]
    simp [M, Finset.sum_const, nsmul_eq_mul]
  have h' : (M : ENNReal) * (ENNReal.ofReal c * μ A) ≤ (M : ENNReal) * μ B := by
    rw [hFint, hGint] at hInt
    simpa [mul_assoc, mul_comm, mul_left_comm] using hInt
  exact (ENNReal.mul_le_mul_iff_right hMne0 hMnetop).mp h'


private lemma parityBias_two_mul_ofReal (x : ℝ) :
    (2 : ENNReal) * ENNReal.ofReal x = ENNReal.ofReal (2 * x) := by
  have htwo : (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) := by simp
  rw [htwo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

private lemma parityBias_energy_localized_measure {n : ℕ} (hn : 1 ≤ n) {rj δ c C η : ℝ}
    (hrj : 0 < rj) (hδ : 0 < δ) (hcpos : 0 < c) (hcδ : c ≤ δ ^ 2 / 8)
    (hjinv : 1 / rj ^ 2 ≤ c) (hη : 0 < η)
    {μ : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure μ]
    (hexch : ∀ p : Equiv.Perm (Fin (n + 1)), μ.map (fun x => x ∘ p) = μ)
    (hsum : ∀ᵐ x ∂μ, ∑ i, x i = n)
    (hBsmall : μ {x | |bridgePath n rj (fun i => (x i : ℤ) - 1) parityBiasHalf| ≤ δ} <
      ENNReal.ofReal (η / 8))
    (hCsmall : μ {x | C < ∑ i, (((x i : ℝ) - 1) / rj) ^ 2} ≤ ENNReal.ofReal (η / 4)) :
    μ {x | ¬ (c * rj ^ 2 ≤ smallDegreeEnergy (Finset.univ.sup x) x ∧
      smallDegreeEnergy (Finset.univ.sup x) x ≤ C * rj ^ 2)} ≤ ENNReal.ofReal η := by
  classical
  let E : (Fin (n + 1) → ℕ) → ℝ := fun x => ∑ i, (((x i : ℝ) - 1) / rj) ^ 2
  let S : (Fin (n + 1) → ℕ) → ℝ := fun x => smallDegreeEnergy (Finset.univ.sup x) x
  let A : Set (Fin (n + 1) → ℕ) := {x | ∑ i, x i = n ∧ E x ≤ δ ^ 2 / 4}
  let Bset : Set (Fin (n + 1) → ℕ) :=
    {x | |bridgePath n rj (fun i => (x i : ℤ) - 1) parityBiasHalf| ≤ δ}
  have hA_bound : μ A ≤ 2 * μ Bset := by
    have hmain := parityBias_exchangeable_measure_le (m := n + 1) (μ := μ)
      (c := (1 / 2 : ℝ)) (A := A) (B := Bset) hexch ?_
    · calc μ A = (2 : ENNReal) * (ENNReal.ofReal (1 / 2) * μ A) := by
            rw [← mul_assoc]
            have h2 : (2 : ENNReal) * ENNReal.ofReal (1 / 2) = 1 := by
              rw [parityBias_two_mul_ofReal]
              norm_num
            rw [h2, one_mul]
        _ ≤ 2 * μ Bset := by gcongr
    · intro x hx
      have hxsum : ∑ i, x i = n := hx.1
      have hxE : E x ≤ δ ^ 2 / 4 := hx.2
      have hjinv' : 1 / rj ^ 2 ≤ δ ^ 2 / 4 := by nlinarith [sq_nonneg δ]
      have hreal := parityBias_perm_majority_of_energy_le hn hrj hδ rfl hjinv' x hxsum
        (by simpa only [E] using hxE)
      have hsum_enn : (∑ p : Equiv.Perm (Fin (n + 1)),
          (if x ∘ p ∈ Bset then (1 : ENNReal) else 0)) =
          ENNReal.ofReal (∑ p : Equiv.Perm (Fin (n + 1)),
            if |bridgePath n rj (fun i => ((x ∘ p) i : ℤ) - 1) parityBiasHalf| ≤ δ
              then (1 : ℝ) else 0) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun p _ => by split_ifs <;> norm_num)]
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : |bridgePath n rj (fun i => ((x ∘ p) i : ℤ) - 1) parityBiasHalf| ≤ δ
        · have hmem : x ∘ p ∈ Bset := by
            simpa only [Bset, Set.mem_ofPred_eq] using hp
          rw [ite_eq_left hmem, ite_eq_left hp]
          simp
        · have hnot : x ∘ p ∉ Bset := by
            simpa only [Bset, Set.mem_ofPred_eq] using hp
          rw [ite_eq_right hnot, ite_eq_right hp]
          simp
      rw [hsum_enn]
      have hof := ENNReal.ofReal_le_ofReal hreal
      rwa [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        ENNReal.ofReal_natCast] at hof
  have hA_small : μ A ≤ ENNReal.ofReal (η / 4) := by
    calc μ A ≤ 2 * μ Bset := hA_bound
      _ ≤ 2 * ENNReal.ofReal (η / 8) := by gcongr
      _ = ENNReal.ofReal (η / 4) := by
          rw [parityBias_two_mul_ofReal]
          congr 1
          ring
  have hBad_le : μ {x | ¬ (c * rj ^ 2 ≤ S x ∧ S x ≤ C * rj ^ 2)} ≤
      μ A + μ {x | C < E x} := by
    have hsub : ∀ᵐ x ∂μ, x ∈ {x | ¬ (c * rj ^ 2 ≤ S x ∧ S x ≤ C * rj ^ 2)} →
        x ∈ A ∪ {x | C < E x} := by
      filter_upwards [hsum] with x hxsum hx
      by_cases hlow : S x < c * rj ^ 2
      · left
        refine ⟨hxsum, ?_⟩
        have hS := parityBias_smallDegreeEnergy_sup_eq_energy hrj.ne' x hxsum
        have hRpos : (0 : ℝ) < rj ^ 2 := by positivity
        have hEq : S x = rj ^ 2 * E x - 1 := by simpa only [S, E] using hS
        rw [hEq] at hlow
        have hlt : rj ^ 2 * E x < c * rj ^ 2 + 1 := by linarith
        have hdiv : E x < (c * rj ^ 2 + 1) / rj ^ 2 := by
          rw [lt_div_iff₀ hRpos]
          simpa only [mul_comm] using hlt
        have heq : (c * rj ^ 2 + 1) / rj ^ 2 = c + 1 / rj ^ 2 := by
          field_simp [hrj.ne']
        rw [heq] at hdiv
        exact hdiv.le.trans (by linarith)
      · by_cases hhigh : C * rj ^ 2 < S x
        · right
          have hS := parityBias_smallDegreeEnergy_sup_eq_energy hrj.ne' x hxsum
          have hRpos : (0 : ℝ) < rj ^ 2 := by positivity
          have hEq : S x = rj ^ 2 * E x - 1 := by simpa only [S, E] using hS
          rw [hEq] at hhigh
          have hlt : C * rj ^ 2 < rj ^ 2 * E x := by linarith
          have hthis : rj ^ 2 * C < rj ^ 2 * E x := by
            rw [mul_comm (rj ^ 2) C]
            exact hlt
          exact (mul_lt_mul_iff_right₀ hRpos).mp hthis
        · exfalso
          exact hx ⟨le_of_not_gt hlow, le_of_not_gt hhigh⟩
    exact (measure_mono_ae hsub).trans (measure_union_le _ _)
  calc μ {x | ¬ (c * rj ^ 2 ≤ S x ∧ S x ≤ C * rj ^ 2)}
      ≤ μ A + μ {x | C < E x} := hBad_le
    _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := add_le_add hA_small hCsmall
    _ = ENNReal.ofReal (η / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)

/-- The energy of the row is of order `r²`, with large probability. -/
theorem exists_measure_energy_localized (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _)) :
    ∀ η : ℝ, 0 < η → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ j in atTop,
      (ν j : Measure (Fin (N j + 1) → ℕ))
        {x | ¬ (c * r j ^ 2 ≤ smallDegreeEnergy (Finset.univ.sup x) x ∧
          smallDegreeEnergy (Finset.univ.sup x) x ≤ C * r j ^ 2)} ≤ ENNReal.ofReal η := by
  have _ := hT
  intro η hη
  obtain ⟨δ, hδpos, hQδ⟩ :=
    parityBias_exists_small_bridge_eval_bound hX hint hQ (ε := η / 16) (by positivity)
  obtain ⟨C, hCpos, hCev⟩ :=
    exists_measure_energy_gt_le hN hexch hsum hr hr' hB (κ := η / 4) (by positivity)
  let c : ℝ := min (δ ^ 2 / 8) (C / 2)
  have hcpos : 0 < c := by
    dsimp only [c]
    exact lt_min (by positivity) (by positivity)
  have hcC : c ≤ C := by
    have h : c ≤ C / 2 := min_le_right _ _
    linarith
  have hcδ : c ≤ δ ^ 2 / 8 := min_le_left _ _
  refine ⟨c, C, hcpos, hcC, ?_⟩
  let Y : ∀ j : ℕ, (Fin (N j + 1) → ℕ) → D 1 ℝ := fun j x =>
    bridgePath (N j) (r j) (fun i => (x i : ℤ) - 1)
  let Pj : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j =>
    ⟨(ν j : Measure (Fin (N j + 1) → ℕ)).map (Y j), inferInstance⟩
  have hPj : Tendsto Pj atTop (𝓝 Q) := by
    have hQeq : (⟨(Q : Measure (D 1 ℝ)).map id, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ)) = Q := by
      apply Subtype.ext
      simp [Measure.map_id]
    have h := hB.tendsto
    rw [hQeq] at h
    simpa only [Pj, Y] using h
  let evalHalf : D 1 ℝ → ℝ := fun f => f parityBiasHalf
  have hcont_half : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), ContinuousAt evalHalf f :=
    parityBias_bridgeLaw_ae_continuousAt_half hX hQ
  have hmeas_eval : Measurable evalHalf :=
    BGW.Skorokhod.measurable_eval parityBiasHalf
  have hmap_tend : Tendsto (fun j => (Pj j).map evalHalf) atTop (𝓝 (Q.map evalHalf)) := by
    apply BGW.Probability.tendsto_map_of_ae_continuousAt hPj
    · intro j
      exact hmeas_eval.aemeasurable
    · exact hcont_half
  let F : Set ℝ := {y : ℝ | |y| ≤ δ}
  have hFclosed : IsClosed F := isClosed_le continuous_abs continuous_const
  have hFmeas : MeasurableSet F := hFclosed.measurableSet
  have hlimsup : atTop.limsup (fun j => ((Pj j).map evalHalf : Measure ℝ) F) ≤
      (Q.map evalHalf : Measure ℝ) F :=
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hmap_tend hFclosed
  have hQ_F : (Q.map evalHalf : Measure ℝ) F ≤ ENNReal.ofReal (η / 16) := by
    rw [ProbabilityMeasure.map_apply' Q hmeas_eval.aemeasurable hFmeas]
    exact hQδ
  have hlimsup_lt : atTop.limsup (fun j => ((Pj j).map evalHalf : Measure ℝ) F) <
      ENNReal.ofReal (η / 8) := by
    refine lt_of_le_of_lt hlimsup ?_
    refine lt_of_le_of_lt hQ_F ?_
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  have hev_map : ∀ᶠ j in atTop, ((Pj j).map evalHalf : Measure ℝ) F < ENNReal.ofReal (η / 8) :=
    eventually_lt_of_limsup_lt hlimsup_lt
  have hmap_eq (j : ℕ) : ((Pj j).map evalHalf : Measure ℝ) F =
      (ν j : Measure (Fin (N j + 1) → ℕ))
        {x | |Y j x parityBiasHalf| ≤ δ} := by
    change ((ν j : Measure (Fin (N j + 1) → ℕ)).map (Y j)).map evalHalf F = _
    rw [Measure.map_map hmeas_eval (measurable_of_countable (Y j))]
    change (Measure.map (fun x => evalHalf (Y j x)) (ν j : Measure (Fin (N j + 1) → ℕ))) F = _
    rw [Measure.map_apply (measurable_of_countable (fun x => evalHalf (Y j x))) hFmeas]
    rfl
  have hN1 : ∀ᶠ j in atTop, 1 ≤ N j :=
    hN.eventually (eventually_ge_atTop 1)
  have hr1 : ∀ᶠ j in atTop, 1 ≤ r j :=
    hr'.eventually (eventually_ge_atTop 1)
  have hinv_small : ∀ᶠ j in atTop, 1 / r j < c := by
    have h_inv : Tendsto (fun j => (r j)⁻¹) atTop (𝓝 0) := by
      have h0 := hr'.inv_tendsto_atTop
      have hfun : r⁻¹ = fun j => (r j)⁻¹ := by funext j; rfl
      rwa [hfun] at h0
    have h_inv' : Tendsto (fun j => 1 / r j) atTop (𝓝 0) := by
      simpa only [one_div] using h_inv
    exact h_inv'.eventually (Iio_mem_nhds hcpos)
  have hinv2 : ∀ᶠ j in atTop, 1 / (r j) ^ 2 ≤ c := by
    filter_upwards [hr1, hinv_small] with j hrj1 hinv1
    have hrjpos := hr j
    have hle : 1 / (r j) ^ 2 ≤ 1 / r j := by
      apply one_div_le_one_div_of_le hrjpos
      nlinarith
    exact hle.trans hinv1.le
  filter_upwards [hev_map, hCev, hN1, hinv2] with j hB_j hC_j hN1_j hinv2_j
  have hB_j' : (ν j : Measure (Fin (N j + 1) → ℕ))
      {x | |Y j x parityBiasHalf| ≤ δ} < ENNReal.ofReal (η / 8) := by
    rwa [hmap_eq j] at hB_j
  exact parityBias_energy_localized_measure (μ := (ν j : Measure (Fin (N j + 1) → ℕ)))
    hN1_j (hr j) hδpos hcpos hcδ hinv2_j hη (hexch j) (hsum j) hB_j' hC_j


private lemma parityBias_four_mul_smallSlotBias {m : ℕ} (a : ℝ) (B : ℕ) (x : Fin m → ℕ) :
    4 * smallSlotBias a B x =
      (∑ i ∈ Finset.univ.filter (fun i => x i ≤ B),
        ((x i : ℝ) - (if Odd (x i) then 1 else 0))) -
      a * smallDegreeEnergy B x := by
  unfold smallSlotBias smallDegreeEnergy
  rw [Finset.mul_sum]
  have hterm : ∀ i ∈ Finset.univ.filter (fun i => x i ≤ B),
      4 * (((x i : ℝ) - (if Odd (x i) then 1 else 0) - a * (x i : ℝ) * ((x i : ℝ) - 1)) / 4) =
        ((x i : ℝ) - (if Odd (x i) then 1 else 0)) - a * ((x i : ℝ) * ((x i : ℝ) - 1)) := by
    intro i _
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma parityBias_sum_sub_odd_eq_even_sub_one {n : ℕ} (x : Fin (n + 1) → ℕ)
    (hsum : ∑ i, x i = n) :
    (∑ i : Fin (n + 1), ((x i : ℝ) - (if Odd (x i) then 1 else 0))) =
      ((Finset.univ.filter fun i => Even (x i)).card : ℝ) - 1 := by
  have hsum_sub : (∑ i : Fin (n + 1), ((x i : ℝ) - (if Odd (x i) then 1 else 0))) =
      (∑ i : Fin (n + 1), (x i : ℝ)) -
        (∑ i : Fin (n + 1), (if Odd (x i) then (1 : ℝ) else 0)) := by
    rw [Finset.sum_sub_distrib]
  have hsumX : (∑ i : Fin (n + 1), (x i : ℝ)) = (n : ℝ) := by exact_mod_cast hsum
  have hodd_sum : (∑ i : Fin (n + 1), (if Odd (x i) then (1 : ℝ) else 0)) =
      ((Finset.univ.filter fun i => Odd (x i)).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hodd_filter : (Finset.univ.filter fun i : Fin (n + 1) => Odd (x i)) =
      Finset.univ \ (Finset.univ.filter fun i => Even (x i)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact ⟨fun h he => (Nat.not_odd_iff_even.mpr he) h, fun h => Nat.not_even_iff_odd.mp h⟩
  have hcard_odd : ((Finset.univ.filter fun i : Fin (n + 1) => Odd (x i)).card : ℝ) =
      ((n : ℝ) + 1) - ((Finset.univ.filter fun i => Even (x i)).card : ℝ) := by
    rw [hodd_filter, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin]
    have hle : (Finset.univ.filter fun i : Fin (n + 1) => Even (x i)).card ≤ n + 1 := by
      calc (Finset.univ.filter fun i : Fin (n + 1) => Even (x i)).card
          ≤ (Finset.univ : Finset (Fin (n + 1))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = n + 1 := by simp
    rw [Nat.cast_sub hle]
    push_cast
    ring
  rw [hsum_sub, hsumX, hodd_sum, hcard_odd]
  ring

private lemma parityBias_tail_nonneg_le {m : ℕ} (B : ℕ) (hB : 0 < B) (x : Fin m → ℕ) :
    0 ≤ ∑ i ∈ Finset.univ.filter (fun i => B < x i),
        ((x i : ℝ) - (if Odd (x i) then 1 else 0)) ∧
      ∑ i ∈ Finset.univ.filter (fun i => B < x i),
        ((x i : ℝ) - (if Odd (x i) then 1 else 0)) ≤
        smallDegreeEnergy (Finset.univ.sup x) x / B := by
  classical
  let F : Finset (Fin m) := Finset.univ.filter (fun i => B < x i)
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hB
  have hterm_nonneg : ∀ i ∈ F, 0 ≤ (x i : ℝ) - (if Odd (x i) then 1 else 0) := by
    intro i hi
    have hgt : B < x i := (Finset.mem_filter.mp hi).2
    have hxi2 : 2 ≤ x i := by omega
    have hxi2R : (2 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hxi2
    have hodd_le : (if Odd (x i) then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
    linarith
  refine ⟨Finset.sum_nonneg hterm_nonneg, ?_⟩
  have hterm_le : ∀ i ∈ F, (x i : ℝ) - (if Odd (x i) then 1 else 0) ≤
      ((x i : ℝ) * ((x i : ℝ) - 1)) / B := by
    intro i hi
    have hgt : B < x i := (Finset.mem_filter.mp hi).2
    have hBle : (B : ℝ) ≤ (x i : ℝ) - 1 := by
      have h1 : B + 1 ≤ x i := Nat.succ_le_of_lt hgt
      have h2 : (B : ℝ) + 1 ≤ (x i : ℝ) := by exact_mod_cast h1
      linarith
    have hxi_nonneg : (0 : ℝ) ≤ (x i : ℝ) := Nat.cast_nonneg _
    have hle_self : (x i : ℝ) - (if Odd (x i) then 1 else 0) ≤ (x i : ℝ) := by
      split_ifs <;> norm_num
    have hge : (x i : ℝ) ≤ ((x i : ℝ) * ((x i : ℝ) - 1)) / B := by
      rw [le_div_iff₀ hBpos]
      have : (x i : ℝ) * B ≤ (x i : ℝ) * ((x i : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hBle hxi_nonneg
      linarith
    exact hle_self.trans hge
  have hS : smallDegreeEnergy (Finset.univ.sup x) x =
      ∑ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1) :=
    parityBias_smallDegreeEnergy_sup_eq_sum x
  have hnonneg_prod : ∀ i : Fin m, 0 ≤ (x i : ℝ) * ((x i : ℝ) - 1) := by
    intro i
    rcases Nat.eq_zero_or_pos (x i) with hx0 | hxpos
    · rw [hx0]; simp
    · have hx1 : (1 : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hxpos
      nlinarith
  have hsum_le : ∑ i ∈ F, (x i : ℝ) * ((x i : ℝ) - 1) ≤
      ∑ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ F)
      (fun i _ _ => hnonneg_prod i)
  calc ∑ i ∈ F, ((x i : ℝ) - (if Odd (x i) then 1 else 0))
      ≤ ∑ i ∈ F, ((x i : ℝ) * ((x i : ℝ) - 1)) / B := Finset.sum_le_sum hterm_le
    _ = (∑ i ∈ F, (x i : ℝ) * ((x i : ℝ) - 1)) / B := by rw [← Finset.sum_div]
    _ ≤ (∑ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1)) / B :=
        div_le_div_of_nonneg_right hsum_le hBpos.le
    _ = smallDegreeEnergy (Finset.univ.sup x) x / B := by rw [← hS]


private lemma parityBias_floor_pos_lt {ε rj : ℝ} (hε : 0 < ε) (hrj : 0 < rj) :
    0 < ⌊ε * rj + 1⌋₊ ∧ ε * rj < ⌊ε * rj + 1⌋₊ := by
  have hprod : 0 < ε * rj := mul_pos hε hrj
  have hpos : 0 < ⌊ε * rj + 1⌋₊ := Nat.floor_pos.mpr (by linarith)
  refine ⟨hpos, ?_⟩
  have hfloor : ⌊ε * rj + 1⌋₊ = ⌊ε * rj⌋₊ + 1 := Nat.floor_add_one hprod.le
  rw [hfloor, Nat.cast_add, Nat.cast_one]
  exact Nat.lt_floor_add_one (ε * rj)

private lemma parityBias_four_mul_smallSlotBias_eq {n B : ℕ} (a : ℝ) (x : Fin (n + 1) → ℕ)
    (hsum : ∑ i, x i = n) :
    4 * smallSlotBias a B x =
      ((Finset.univ.filter fun i => Even (x i)).card : ℝ) - 1 -
        (∑ i ∈ Finset.univ.filter (fun i => B < x i),
          ((x i : ℝ) - (if Odd (x i) then 1 else 0))) -
        a * smallDegreeEnergy B x := by
  classical
  let u : Fin (n + 1) → ℝ := fun i => (x i : ℝ) - (if Odd (x i) then 1 else 0)
  have hfour := parityBias_four_mul_smallSlotBias a B x
  have htot := parityBias_sum_sub_odd_eq_even_sub_one x hsum
  have hsplit : (∑ i ∈ Finset.univ.filter (fun i => x i ≤ B), u i) +
      (∑ i ∈ Finset.univ.filter (fun i => ¬ x i ≤ B), u i) = ∑ i, u i :=
    Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i => x i ≤ B) (f := u)
  have hfilter : Finset.univ.filter (fun i : Fin (n + 1) => ¬ x i ≤ B) =
      Finset.univ.filter (fun i => B < x i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  rw [hfilter] at hsplit
  have hsum_le : ∑ i ∈ Finset.univ.filter (fun i => x i ≤ B), u i =
      ((Finset.univ.filter fun i => Even (x i)).card : ℝ) - 1 -
        (∑ i ∈ Finset.univ.filter (fun i => B < x i), u i) := by
    linarith
  rw [hfour, hsum_le]

private lemma parityBias_slotBias_measure {n : ℕ} {rj ε τ C β : ℝ} {a : ℝ}
    (hrj : 0 < rj) (hε : 0 < ε) (hτ : 0 < τ) (hCpos : 0 < C) (ha : 0 ≤ a)
    {μ : Measure (Fin (n + 1) → ℕ)} [IsProbabilityMeasure μ]
    (hsum : ∀ᵐ x ∂μ, ∑ i, x i = n)
    {η : ℝ} (hη : 0 < η)
    (hEnergyUpper : μ {x | C * rj ^ 2 < smallDegreeEnergy (Finset.univ.sup x) x} ≤
      ENNReal.ofReal (η / 6))
    (hOdd : μ {x | 4 * τ / 3 < |((Finset.univ.filter fun i => Even (x i)).card : ℝ) /
      rj ^ 2 - 2 * a * β|} ≤ ENNReal.ofReal (η / 6))
    (hSmall : μ {x | (4 * τ / 3) / (1 + a) <
      |smallDegreeEnergy ⌊ε * rj + 1⌋₊ x / rj ^ 2 - 2 * β|} ≤ ENNReal.ofReal (η / 6))
    (hTailSmall : C / (ε * rj) + 1 / rj ^ 2 ≤ 4 * τ / 3) :
    μ {x | τ * rj ^ 2 < |smallSlotBias a ⌊ε * rj + 1⌋₊ x|} ≤ ENNReal.ofReal η := by
  classical
  let B : ℕ := ⌊ε * rj + 1⌋₊
  let S : (Fin (n + 1) → ℕ) → ℝ := fun x => smallDegreeEnergy (Finset.univ.sup x) x
  let S_B : (Fin (n + 1) → ℕ) → ℝ := fun x => smallDegreeEnergy B x
  let Eeven : (Fin (n + 1) → ℕ) → ℝ := fun x =>
    ((Finset.univ.filter fun i => Even (x i)).card : ℝ)
  let tail : (Fin (n + 1) → ℕ) → ℝ := fun x =>
    ∑ i ∈ Finset.univ.filter (fun i => B < x i),
      ((x i : ℝ) - (if Odd (x i) then 1 else 0))
  let A1 : Set (Fin (n + 1) → ℕ) := {x | C * rj ^ 2 < S x}
  let A2 : Set (Fin (n + 1) → ℕ) := {x | 4 * τ / 3 < |Eeven x / rj ^ 2 - 2 * a * β|}
  let A3 : Set (Fin (n + 1) → ℕ) :=
    {x | (4 * τ / 3) / (1 + a) < |S_B x / rj ^ 2 - 2 * β|}
  let W : Set (Fin (n + 1) → ℕ) := {x | τ * rj ^ 2 < |smallSlotBias a B x|}
  have hfloor := parityBias_floor_pos_lt hε hrj
  have hBpos_nat : 0 < B := hfloor.1
  have hBge : ε * rj ≤ B := hfloor.2.le
  have hBpos : (0 : ℝ) < B := by exact_mod_cast hBpos_nat
  have hW_sub : ∀ᵐ x ∂μ, x ∈ W → x ∈ (A1 ∪ A2) ∪ A3 := by
    filter_upwards [hsum] with x hxsum hxW
    by_cases h1 : x ∈ A1
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : x ∈ A2
      · exact Or.inl (Or.inr h2)
      · by_cases h3 : x ∈ A3
        · exact Or.inr h3
        · exfalso
          have hSle : S x ≤ C * rj ^ 2 := le_of_not_gt h1
          have hEeven_abs : |Eeven x / rj ^ 2 - 2 * a * β| ≤ 4 * τ / 3 :=
            le_of_not_gt h2
          have hSabs : |S_B x / rj ^ 2 - 2 * β| ≤ (4 * τ / 3) / (1 + a) :=
            le_of_not_gt h3
          have htail := parityBias_tail_nonneg_le B hBpos_nat x
          have htail_nonneg : 0 ≤ tail x := htail.1
          have hfour := parityBias_four_mul_smallSlotBias_eq (B := B) a x hxsum
          have hnorm : 4 * smallSlotBias a B x / rj ^ 2 =
              (Eeven x / rj ^ 2 - 2 * a * β) - a * (S_B x / rj ^ 2 - 2 * β) -
                1 / rj ^ 2 - tail x / rj ^ 2 := by
            rw [hfour]
            field_simp [hrj.ne']
            ring
          have htail_bound : tail x / rj ^ 2 ≤ C / (ε * rj) := by
            have hrj2pos : (0 : ℝ) < rj ^ 2 := by positivity
            have hεrj_pos : (0 : ℝ) < ε * rj := mul_pos hε hrj
            have h1' : tail x / rj ^ 2 ≤ (S x / B) / rj ^ 2 :=
              div_le_div_of_nonneg_right htail.2 hrj2pos.le
            have h2' : (S x / B) / rj ^ 2 ≤ (C * rj ^ 2 / B) / rj ^ 2 := by
              apply div_le_div_of_nonneg_right _ hrj2pos.le
              exact div_le_div_of_nonneg_right hSle hBpos.le
            have h3' : (C * rj ^ 2 / B) / rj ^ 2 = C / B := by
              field_simp [hBpos.ne', hrj.ne']
            have h4' : C / B ≤ C / (ε * rj) :=
              div_le_div_of_nonneg_left hCpos.le hεrj_pos hBge
            linarith
          have haδ₂ : a * ((4 * τ / 3) / (1 + a)) ≤ 4 * τ / 3 := by
            have h1a : 0 < 1 + a := by linarith
            have hle : a / (1 + a) ≤ 1 := (div_le_one h1a).mpr (by linarith)
            have heq : a * ((4 * τ / 3) / (1 + a)) = (a / (1 + a)) * (4 * τ / 3) := by
              field_simp [h1a.ne']
            rw [heq]
            nlinarith [hτ]
          have habs : |4 * smallSlotBias a B x / rj ^ 2| ≤
              |Eeven x / rj ^ 2 - 2 * a * β| + a * |S_B x / rj ^ 2 - 2 * β| +
                1 / rj ^ 2 + tail x / rj ^ 2 := by
            rw [hnorm]
            set X : ℝ := Eeven x / rj ^ 2 - 2 * a * β
            set Y : ℝ := S_B x / rj ^ 2 - 2 * β
            set T : ℝ := tail x / rj ^ 2
            have hT_abs : |T| = T := abs_of_nonneg (by positivity)
            have h1_abs : |1 / rj ^ 2| = 1 / rj ^ 2 := by
              rw [abs_of_nonneg (by positivity)]
            have haY : |a * Y| = a * |Y| := by
              rw [abs_mul, abs_of_nonneg ha]
            calc |X - a * Y - 1 / rj ^ 2 - T|
                ≤ |X - a * Y - 1 / rj ^ 2| + |T| := abs_sub _ _
              _ = |X - a * Y - 1 / rj ^ 2| + T := by rw [hT_abs]
              _ ≤ (|X - a * Y| + |1 / rj ^ 2|) + T := by
                    gcongr
                    exact abs_sub _ _
              _ = |X - a * Y| + 1 / rj ^ 2 + T := by rw [h1_abs]
              _ ≤ (|X| + |a * Y|) + 1 / rj ^ 2 + T := by
                    have := abs_sub X (a * Y)
                    linarith
              _ = |X| + a * |Y| + 1 / rj ^ 2 + T := by rw [haY]
          have hbound : |Eeven x / rj ^ 2 - 2 * a * β| +
              a * |S_B x / rj ^ 2 - 2 * β| + 1 / rj ^ 2 + tail x / rj ^ 2 ≤ 4 * τ := by
            have h1a : 0 ≤ a := ha
            have h2a : a * |S_B x / rj ^ 2 - 2 * β| ≤ 4 * τ / 3 := by
              have := mul_le_mul_of_nonneg_left hSabs ha
              linarith
            linarith
          have h4 : 4 * |smallSlotBias a B x| / rj ^ 2 ≤ 4 * τ := by
            have h := habs.trans hbound
            rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
              abs_of_pos (by positivity : (0 : ℝ) < rj ^ 2)] at h
            exact h
          have hrj2pos : (0 : ℝ) < rj ^ 2 := by positivity
          have hsmall_le : |smallSlotBias a B x| ≤ τ * rj ^ 2 := by
            have h := h4
            rw [div_le_iff₀ hrj2pos] at h
            nlinarith
          exact not_lt_of_ge hsmall_le hxW
  calc μ W ≤ μ ((A1 ∪ A2) ∪ A3) := measure_mono_ae hW_sub
    _ ≤ μ (A1 ∪ A2) + μ A3 := measure_union_le _ _
    _ ≤ (μ A1 + μ A2) + μ A3 := by gcongr; exact measure_union_le _ _
    _ ≤ (ENNReal.ofReal (η / 6) + ENNReal.ofReal (η / 6)) + ENNReal.ofReal (η / 6) := by
        gcongr
    _ = ENNReal.ofReal (η / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)

/-- Under the parity condition the bias of the small slots is a small part of `r²`. -/
theorem exists_measure_slotBias_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _))
    {a : ℝ} (ha : 0 ≤ a) (ha0 : T.β = 0 → a = 0)
    (hodd : ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
      (ν j : Measure (Fin (N j + 1) → ℕ)) {x | ε < |((Finset.univ.filter fun i => Even (x i)).card : ℝ) /
        (r j) ^ 2 - 2 * a * T.β|}) atTop (𝓝 0)) :
    ∀ τ η : ℝ, 0 < τ → 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ᶠ j in atTop,
      (ν j : Measure (Fin (N j + 1) → ℕ))
        {x | τ * r j ^ 2 < |smallSlotBias a ⌊ε * r j + 1⌋₊ x|} ≤ ENNReal.ofReal η := by
  have _ := ha0
  intro τ η hτ hη
  let δ₁ : ℝ := 4 * τ / 3
  let δ₂ : ℝ := (4 * τ / 3) / (1 + a)
  have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; positivity
  have hδ₂ : 0 < δ₂ := by dsimp only [δ₂]; positivity
  obtain ⟨c, C, hcpos, hcC, hloc⟩ :=
    exists_measure_energy_localized hT hX hint hQ hN hexch hsum hr hr' hB (η / 6) (by positivity)
  have hCpos : 0 < C := lt_of_lt_of_le hcpos hcC
  have hEnergyUpper : ∀ᶠ j in atTop,
      (ν j : Measure (Fin (N j + 1) → ℕ))
        {x | C * r j ^ 2 < smallDegreeEnergy (Finset.univ.sup x) x} ≤
        ENNReal.ofReal (η / 6) := by
    filter_upwards [hloc] with j hj
    refine (measure_mono ?_).trans hj
    intro x hx hgood
    exact not_lt_of_ge hgood.2 hx
  have hodd_ev : ∀ᶠ j in atTop,
      (ν j : Measure (Fin (N j + 1) → ℕ))
        {x | δ₁ < |((Finset.univ.filter fun i => Even (x i)).card : ℝ) /
          (r j) ^ 2 - 2 * a * T.β|} ≤ ENNReal.ofReal (η / 6) := by
    have h := (hodd δ₁ hδ₁).eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : 0 < η / 6)))
    filter_upwards [h] with j hj
    exact hj.le
  have h_inv : Tendsto (fun j => (r j)⁻¹) atTop (𝓝 0) := by
    have h0 := hr'.inv_tendsto_atTop
    have hfun : r⁻¹ = fun j => (r j)⁻¹ := by funext j; rfl
    rwa [hfun] at h0
  obtain ⟨ε₀, hε₀pos, hsmall_ev⟩ :=
    smallDegreeEnergy_converges hT hX hint hQ hN hexch hsum hr hr' hB δ₂ (η / 6) hδ₂ (by positivity)
  refine ⟨ε₀, hε₀pos, ?_⟩
  intro ε hε hεε₀
  have htail_ev : ∀ᶠ j in atTop, C / (ε * r j) + 1 / (r j) ^ 2 ≤ 4 * τ / 3 := by
    have hterm1 : Tendsto (fun j => C / (ε * r j)) atTop (𝓝 0) := by
      have hfun : (fun j => C / (ε * r j)) = fun j => (C / ε) * (r j)⁻¹ := by
        funext j
        field_simp [hε.ne', (hr j).ne']
      rw [hfun]
      simpa using h_inv.const_mul (C / ε)
    have hterm2 : Tendsto (fun j => 1 / (r j) ^ 2) atTop (𝓝 0) := by
      have hfun : (fun j => 1 / (r j) ^ 2) = fun j => ((r j)⁻¹) ^ 2 := by
        funext j
        field_simp [(hr j).ne']
      rw [hfun]
      simpa using h_inv.pow 2
    have hsum : Tendsto (fun j => C / (ε * r j) + 1 / (r j) ^ 2) atTop (𝓝 0) := by
      simpa using hterm1.add hterm2
    have hev := hsum.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 4 * τ / 3))
    filter_upwards [hev] with j hj
    exact hj.le
  filter_upwards [hsmall_ev ε hε hεε₀, hEnergyUpper, hodd_ev, htail_ev] with j hsmall_j hC_j hodd_j htail_j
  exact parityBias_slotBias_measure (μ := (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hr j) hε hτ hCpos ha (hsum j) hη hC_j hodd_j hsmall_j htail_j

end LevyMaps
