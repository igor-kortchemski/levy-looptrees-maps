module

public import LevyMaps.Proofs.Corollary31.WordDefinitions
public import BGW.Probability.BridgeConvergence.TiltedA2Aux
public import BGW.Probability.RandomWalk.Basic
public import BGW.Probability.Rounding
public import BGW.Skorokhod.MeasurableMaps
public import BGW.Probability.RealWalkExitCount
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# The density of a prefix of a walk bridge
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps BGW.StableTrees
open scoped NNReal ENNReal unitInterval BigOperators Classical

namespace Cor31

open BGW.Probability.RandomWalk BGW.StableTrees.Attraction
open BGW.Probability.BridgeConvergence (prefixLaw endValue)

private noncomputable def splitJoin {a b n : ℕ} (h : a + b = n)
    (u : Fin a → ℤ) (v : Fin b → ℤ) : Fin n → ℤ :=
  fun i => Fin.append u v (Fin.cast h.symm i)

private def splitLeft {a b n : ℕ} (h : a + b = n) (p : Fin n → ℤ) : Fin a → ℤ :=
  fun i => p (Fin.cast h (Fin.castAdd b i))

private def splitRight {a b n : ℕ} (h : a + b = n) (p : Fin n → ℤ) : Fin b → ℤ :=
  fun j => p (Fin.cast h (Fin.natAdd a j))

private lemma splitJoin_split {a b n : ℕ} (h : a + b = n) (p : Fin n → ℤ) :
    splitJoin h (splitLeft h p) (splitRight h p) = p := by
  funext i
  let j : Fin (a + b) := Fin.cast h.symm i
  have hi : i = Fin.cast h j := by simp [j]
  rw [hi]
  induction j using Fin.addCases with
  | left l => simp [splitJoin, splitLeft]
  | right l => simp [splitJoin, splitRight]

private lemma splitJoin_apply_left {a b n : ℕ} (h : a + b = n)
    (u : Fin a → ℤ) (v : Fin b → ℤ) (i : Fin n) (hi : (i : ℕ) < a) :
    splitJoin h u v i = u ⟨(i : ℕ), hi⟩ := by
  unfold splitJoin
  have hcast : Fin.cast h.symm i = Fin.castAdd b ⟨(i : ℕ), hi⟩ := Fin.ext rfl
  rw [hcast, Fin.append_left]

private lemma sum_splitJoin {a b n : ℕ} (h : a + b = n)
    (u : Fin a → ℤ) (v : Fin b → ℤ) :
    (∑ i, splitJoin h u v i) = (∑ i, u i) + ∑ j, v j := by
  change (∑ i : Fin n, Fin.append u v (Fin.cast h.symm i)) = _
  calc
    (∑ i : Fin n, Fin.append u v (Fin.cast h.symm i)) =
        ∑ j : Fin (a + b), Fin.append u v j :=
      Fintype.sum_equiv (finCongr h.symm) _ _ (fun _ => rfl)
    _ = (∑ i, u i) + ∑ j, v j := by simp [Fin.sum_univ_add]

private noncomputable def splitEquiv {a b n : ℕ} (h : a + b = n) :
    (Fin n → ℤ) ≃ᵐ (Fin a → ℤ) × (Fin b → ℤ) where
  toFun p := (splitLeft h p, splitRight h p)
  invFun z := splitJoin h z.1 z.2
  left_inv := splitJoin_split h
  right_inv z := by
    apply Prod.ext <;> funext i <;>
      simp [splitLeft, splitRight, splitJoin]
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_of_countable _

private theorem map_splitEquiv_intIncrementLaw (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {a b n : ℕ} (h : a + b = n) :
    Measure.map (splitEquiv h) (intIncrementLaw ν n) =
      (intIncrementLaw ν a).prod (intIncrementLaw ν b) := by
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton z)]
  have hpre : splitEquiv h ⁻¹' {z} = {splitJoin h z.1 z.2} := by
    ext p
    change splitEquiv h p = z ↔ p = splitJoin h z.1 z.2
    constructor
    · intro hp
      rw [← hp]
      exact (splitJoin_split h p).symm
    · intro hp
      rw [hp]
      exact (splitEquiv h).apply_symm_apply z
  rw [hpre]
  have hz : ({z} : Set ((Fin a → ℤ) × (Fin b → ℤ))) = {z.1} ×ˢ {z.2} := by
    ext p
    simp
  rw [hz, Measure.prod_prod]
  simp only [intIncrementLaw]
  have hsig : ∀ i : Fin n, SigmaFinite ν := fun _ =>
    ⟨⟨⟨fun _ => Set.univ, fun _ => trivial, fun _ => by
      rw [measure_univ]
      exact ENNReal.one_lt_top, iUnion_const _⟩⟩⟩
  simp only [Measure.pi_singleton]
  calc
    (∏ i : Fin n, ν {Fin.append z.1 z.2 (Fin.cast h.symm i)}) =
        ∏ j : Fin (a + b), ν {Fin.append z.1 z.2 j} :=
      Fintype.prod_equiv (finCongr h.symm) _ _ (fun _ => rfl)
    _ = (∏ i : Fin a, ν {z.1 i}) * (∏ i : Fin b, ν {z.2 i}) := by
      simp [Fin.prod_univ_add]

private lemma measurable_centeredIncrements_cor31 (m : ℕ) (μ : ℝ) :
    Measurable (fun y : Fin m → ℤ => centeredIncrements μ y) := by
  apply measurable_pi_iff.mpr
  intro j
  by_cases hj : j < m
  · have hcomp : Measurable (fun y : Fin m → ℤ => ((y ⟨j, hj⟩ : ℤ) : ℝ) - μ) :=
      ((measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
        (measurable_pi_apply (⟨j, hj⟩ : Fin m))).sub_const μ
    simpa [centeredIncrements, hj] using hcomp
  · have hconst : Measurable (fun _ : Fin m → ℤ => (0 : ℝ)) := measurable_const
    simp [centeredIncrements, hj]

private lemma measurable_centeredPath_cor31 (m : ℕ) (μ r : ℝ) :
    Measurable (fun y : Fin m → ℤ => centeredPath μ r y) :=
  (measurable_realStepPath 1 m r).comp (measurable_centeredIncrements_cor31 m μ)

private lemma partialSum_centeredIncrements_splitJoin_le {a b n : ℕ} (h : a + b = n)
    (μ : ℝ) (u : Fin a → ℤ) (v : Fin b → ℤ) :
    BGW.Probability.RealWalk.partialSum
        (centeredIncrements μ (splitJoin h u v)) a =
      (∑ i : Fin a, (u i : ℝ)) - (a : ℝ) * μ := by
  unfold BGW.Probability.RealWalk.partialSum
  rw [← Fin.sum_univ_eq_sum_range
    (fun i => centeredIncrements μ (splitJoin h u v) i) a]
  have hterm : ∀ i : Fin a,
      centeredIncrements μ (splitJoin h u v) i = (u i : ℝ) - μ := by
    intro i
    have hi : (i : ℕ) < n := by omega
    simp [centeredIncrements, hi]
    exact splitJoin_apply_left h u v (⟨(i : ℕ), hi⟩ : Fin n) i.isLt
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib]
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma restrict_centeredPath_splitJoin_eq {a b n : ℕ} (h : a + b = n)
    (μ r : ℝ) {s : ℝ≥0} (hs : (s : ℝ) ≤ 1)
    (hfloor : a = ⌊(s : ℝ) * (n : ℝ)⌋₊)
    (u : Fin a → ℤ) (v : Fin b → ℤ) :
    BGW.Skorokhod.restrict hs (centeredPath μ r (splitJoin h u v)) =
      BGW.Skorokhod.restrict hs
        (centeredPath μ r (splitJoin h u (fun _ => 0))) := by
  apply BGW.Skorokhod.ext
  intro t
  change (centeredPath μ r (splitJoin h u v))
      ⟨(t : ℝ), t.2.1, t.2.2.trans hs⟩ =
    (centeredPath μ r (splitJoin h u (fun _ => 0)))
      ⟨(t : ℝ), t.2.1, t.2.2.trans hs⟩
  simp only [centeredPath, BGW.Skorokhod.realStepPath_apply]
  congr 1
  have hfloor' : ⌊(n : ℝ) * (s : ℝ)⌋₊ = a := by
    rw [mul_comm]
    exact hfloor.symm
  have hqle : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ a := by
    rw [← hfloor']
    apply Nat.floor_mono
    have ht : (t : ℝ) ≤ (s : ℝ) := t.2.2
    exact mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
  unfold BGW.Probability.RealWalk.partialSum
  apply Finset.sum_congr rfl
  intro i hi
  have hit : i < ⌊(n : ℝ) * (t : ℝ)⌋₊ := Finset.mem_range.mp hi
  have hia : i < a := lt_of_lt_of_le hit hqle
  have hin : i < n := lt_of_lt_of_le hia (by omega)
  simp [centeredIncrements, hin]
  exact (splitJoin_apply_left h u v (⟨i, hin⟩ : Fin n) hia).trans
    (splitJoin_apply_left h u (fun _ => 0) (⟨i, hin⟩ : Fin n) hia).symm

private lemma endValue_restrict_centeredPath_splitJoin {a b n : ℕ} (h : a + b = n)
    (μ r : ℝ) {s : ℝ≥0} (hs : (s : ℝ) ≤ 1)
    (hfloor : a = ⌊(s : ℝ) * (n : ℝ)⌋₊)
    (u : Fin a → ℤ) (v : Fin b → ℤ) :
    endValue s (BGW.Skorokhod.restrict hs (centeredPath μ r (splitJoin h u v))) =
      (((∑ i : Fin a, u i : ℤ) : ℝ) - (a : ℝ) * μ) / r := by
  have hfloor' : ⌊(n : ℝ) * (s : ℝ)⌋₊ = a := by
    rw [mul_comm]
    exact hfloor.symm
  unfold endValue
  change (BGW.Skorokhod.restrict hs (centeredPath μ r (splitJoin h u v)))
      ⟨(s : ℝ), s.coe_nonneg, le_rfl⟩ = _
  change (centeredPath μ r (splitJoin h u v)) ⟨(s : ℝ), s.coe_nonneg, hs⟩ = _
  simp only [centeredPath, BGW.Skorokhod.realStepPath_apply]
  rw [hfloor', partialSum_centeredIncrements_splitJoin_le h μ u v]
  congr 1
  rw [Int.cast_sum]

/-- The exact discrete prefix density for the moving endpoint, relative to the free
centered walk at the same clock and scale. -/
theorem centeredBridge_prefix_density (ν : Measure ℤ) [IsProbabilityMeasure ν]
    {m : ℕ} {b : ℤ} {r : ℝ} (hr : 0 < r)
    (hb : intIncrementLaw ν m (endpointEvent m b) ≠ 0)
    (s : ℝ≥0) (hs : s ∈ Ioo (0 : ℝ≥0) 1) :
    (prefixLaw (centeredBridgeLaw ν m b r hb) s hs.2.le).toMeasure =
      ((intIncrementLaw ν m).map
        (fun y => BGW.Skorokhod.restrict (show (s : ℝ) ≤ 1 by exact_mod_cast hs.2.le)
          (centeredPath (mean ν) r y))).withDensity
        (fun f => ENNReal.ofReal (movingRatio ν m b r s (endValue s f))) := by
  let μ : ℝ := mean ν
  let j : ℕ := ⌊(s : ℝ) * (m : ℝ)⌋₊
  let k : ℕ := m - j
  have hsR : (s : ℝ) ≤ 1 := by exact_mod_cast hs.2.le
  have hsj : j ≤ m := by
    apply Nat.floor_le_of_le
    have hs0 : 0 ≤ (s : ℝ) := s.coe_nonneg
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hjk : j + k = m := by
    dsimp only [k]
    omega
  let F : (Fin m → ℤ) → D (s : ℝ) ℝ :=
    fun y => BGW.Skorokhod.restrict hsR (centeredPath μ r y)
  let G : (Fin j → ℤ) → D (s : ℝ) ℝ :=
    fun u => F (splitJoin hjk u (fun _ => 0))
  let Y : (Fin k → ℤ) → ℤ := fun v => ∑ i, v i
  let q : D (s : ℝ) ℝ → ℤ :=
    fun x => ⌊r * endValue s x + (j : ℝ) * μ + 1 / 2⌋
  let T : ((Fin j → ℤ) × (Fin k → ℤ)) → ℤ := fun z => q (G z.1) + Y z.2
  let E : Set ((Fin j → ℤ) × (Fin k → ℤ)) := {z | q (G z.1) + Y z.2 = b}
  have hF : Measurable F :=
    (BGW.Skorokhod.measurable_restrict hsR).comp
      (measurable_centeredPath_cor31 m μ r)
  have hG : Measurable G := hF.comp (measurable_of_countable _)
  have hGfst : Measurable (fun z : (Fin j → ℤ) × (Fin k → ℤ) => G z.1) :=
    hG.comp measurable_fst
  have hq : Measurable q := by
    have hend : Measurable (fun x : D (s : ℝ) ℝ => endValue s x) :=
      measurable_eval (E := ℝ) (t := ⟨(s : ℝ), s.coe_nonneg, le_rfl⟩)
    exact Int.measurable_floor.comp
      ((((measurable_const.mul hend).add_const ((j : ℝ) * μ)).add_const (1 / 2)))
  have hG_eq_F : ∀ (u : Fin j → ℤ) (v : Fin k → ℤ),
      F (splitJoin hjk u v) = G u := by
    intro u v
    exact restrict_centeredPath_splitJoin_eq hjk μ r hsR rfl u v
  have hqG : ∀ u : Fin j → ℤ, q (G u) = ∑ i, u i := by
    intro u
    dsimp only [q, G, F]
    rw [← round_eq]
    have hend := endValue_restrict_centeredPath_splitJoin hjk μ r hsR rfl
      u (fun _ => 0)
    rw [hend]
    have hval : r * ((((∑ i : Fin j, u i : ℤ) : ℝ) - (j : ℝ) * μ) / r) +
        (j : ℝ) * μ = ((∑ i : Fin j, u i : ℤ) : ℝ) := by
      field_simp [hr.ne']
      ring
    rw [hval, round_intCast]
  have hT_split : ∀ p : Fin m → ℤ, T (splitEquiv hjk p) = ∑ i, p i := by
    intro p
    change q (G (splitLeft hjk p)) + Y (splitRight hjk p) = ∑ i, p i
    rw [hqG (splitLeft hjk p)]
    change (∑ i : Fin j, splitLeft hjk p i) +
        (∑ i : Fin k, splitRight hjk p i) = ∑ i : Fin m, p i
    rw [← sum_splitJoin hjk, splitJoin_split]
  have hEv : splitEquiv hjk '' endpointEvent m b = E := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      change T (splitEquiv hjk p) = b
      rw [hT_split p]
      exact hp
    · intro hz
      refine ⟨(splitEquiv hjk).symm z, ?_, (splitEquiv hjk).apply_symm_apply z⟩
      change ∑ i, (splitEquiv hjk).symm z i = b
      change T z = b at hz
      have hz' : T (splitEquiv hjk ((splitEquiv hjk).symm z)) = b := by
        simpa [(splitEquiv hjk).apply_symm_apply z] using hz
      rw [hT_split] at hz'
      exact hz'
  have hEmeas : MeasurableSet E := (Set.to_countable E).measurableSet
  have hE0 : ((intIncrementLaw ν j).prod (intIncrementLaw ν k)) E ≠ 0 := by
    rw [← map_splitEquiv_intIncrementLaw ν hjk]
    rw [Measure.map_apply (splitEquiv hjk).measurable hEmeas]
    have hpre : splitEquiv hjk ⁻¹' E = endpointEvent m b := by
      ext p
      constructor
      · intro hp
        change T (splitEquiv hjk p) = b at hp
        rw [hT_split p] at hp
        exact hp
      · intro hp
        change T (splitEquiv hjk p) = b
        rw [hT_split p]
        exact hp
    rw [hpre]
    exact hb
  have hYlaw : Measure.map Y (intIncrementLaw ν k) = intWalk ν k := by
    simpa [Y, intIncrementLaw] using map_sum_pi_eq_intWalk ν k
  have hTlaw : Measure.map T ((intIncrementLaw ν j).prod (intIncrementLaw ν k)) =
      intWalk ν m := by
    rw [← map_splitEquiv_intIncrementLaw ν hjk]
    rw [Measure.map_map (measurable_of_countable _) (splitEquiv hjk).measurable]
    have hcompT : T ∘ (splitEquiv hjk) = (fun p : Fin m → ℤ => ∑ i, p i) := by
      funext p
      exact hT_split p
    rw [hcompT]
    simpa [intIncrementLaw] using map_sum_pi_eq_intWalk ν m
  have hfst : Measure.map Prod.fst
      ((intIncrementLaw ν j).prod (intIncrementLaw ν k)) = intIncrementLaw ν j := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hcomp_split : F = (fun z : (Fin j → ℤ) × (Fin k → ℤ) => G z.1) ∘ (splitEquiv hjk) := by
    funext p
    change F p = G (splitLeft hjk p)
    have h := hG_eq_F (splitLeft hjk p) (splitRight hjk p)
    rw [splitJoin_split] at h
    exact h
  have hFmap : Measure.map F (intIncrementLaw ν m) = Measure.map G (intIncrementLaw ν j) := by
    calc
      Measure.map F (intIncrementLaw ν m) =
          Measure.map ((fun z : (Fin j → ℤ) × (Fin k → ℤ) => G z.1) ∘ (splitEquiv hjk))
            (intIncrementLaw ν m) := by rw [hcomp_split]
      _ = Measure.map (fun z : (Fin j → ℤ) × (Fin k → ℤ) => G z.1)
            (Measure.map (splitEquiv hjk) (intIncrementLaw ν m)) :=
          (Measure.map_map hGfst (splitEquiv hjk).measurable).symm
      _ = Measure.map (fun z : (Fin j → ℤ) × (Fin k → ℤ) => G z.1)
            ((intIncrementLaw ν j).prod (intIncrementLaw ν k)) := by
          rw [map_splitEquiv_intIncrementLaw ν hjk]
      _ = Measure.map G (intIncrementLaw ν j) := by
          conv_rhs => rw [← hfst]
          exact (Measure.map_map hG measurable_fst).symm
  have hLHS :
      (prefixLaw (centeredBridgeLaw ν m b r hb) s hs.2.le).toMeasure =
        Measure.map F ((intIncrementLaw ν m)[| endpointEvent m b]) := by
    unfold prefixLaw centeredBridgeLaw endpointLaw
    change (Measure.map (BGW.Skorokhod.restrict hsR)
        (Measure.map (fun y : Fin m → ℤ => centeredPath μ r y)
          ((intIncrementLaw ν m)[| endpointEvent m b]))) =
      Measure.map F ((intIncrementLaw ν m)[| endpointEvent m b])
    rw [Measure.map_map (BGW.Skorokhod.measurable_restrict hsR)
      (measurable_centeredPath_cor31 m μ r)]
    rfl
  have hLHScond :
      Measure.map F ((intIncrementLaw ν m)[| endpointEvent m b]) =
        Measure.map (fun z : (Fin j → ℤ) × (Fin k → ℤ) => G z.1)
          (((intIncrementLaw ν j).prod (intIncrementLaw ν k))[| E]) := by
    have hcond := BGW.Probability.BridgeConvergence.map_cond_measurableEquiv_aux
      (splitEquiv hjk) (intIncrementLaw ν m) (endpointEvent m b)
      (Set.to_countable (endpointEvent m b)).measurableSet
    rw [hEv] at hcond
    rw [map_splitEquiv_intIncrementLaw ν hjk] at hcond
    calc
      Measure.map F ((intIncrementLaw ν m)[| endpointEvent m b]) =
          Measure.map ((fun z : (Fin j → ℤ) × (Fin k → ℤ) => G z.1) ∘ (splitEquiv hjk))
            ((intIncrementLaw ν m)[| endpointEvent m b]) := by rw [hcomp_split]
      _ = Measure.map (fun z : (Fin j → ℤ) × (Fin k → ℤ) => G z.1)
            (Measure.map (splitEquiv hjk) ((intIncrementLaw ν m)[| endpointEvent m b])) :=
          (Measure.map_map hGfst (splitEquiv hjk).measurable).symm
      _ = Measure.map (fun z : (Fin j → ℤ) × (Fin k → ℤ) => G z.1)
            (((intIncrementLaw ν j).prod (intIncrementLaw ν k))[| E]) := by
          rw [hcond]
  have haux := BGW.Probability.BridgeConvergence.map_conditioned_sum_withDensity_aux
    (intIncrementLaw ν j) (intIncrementLaw ν k) G Y q hG
    (measurable_of_countable _) hq hE0
  have hdens :
      (fun x : D (s : ℝ) ℝ =>
        ENNReal.ofReal
          (((Measure.map Y (intIncrementLaw ν k)) {b - q x}).toReal /
            ((Measure.map T ((intIncrementLaw ν j).prod (intIncrementLaw ν k))) {b}).toReal))
      = fun f => ENNReal.ofReal (movingRatio ν m b r s (endValue s f)) := by
    funext x
    rw [hYlaw, hTlaw]
    congr 1
  calc
    (prefixLaw (centeredBridgeLaw ν m b r hb) s hs.2.le).toMeasure
        = Measure.map F ((intIncrementLaw ν m)[| endpointEvent m b]) := hLHS
    _ = Measure.map (fun z : (Fin j → ℤ) × (Fin k → ℤ) => G z.1)
          (((intIncrementLaw ν j).prod (intIncrementLaw ν k))[| E]) := hLHScond
    _ = (Measure.map G (intIncrementLaw ν j)).withDensity
          (fun x : D (s : ℝ) ℝ =>
            ENNReal.ofReal
              (((Measure.map Y (intIncrementLaw ν k)) {b - q x}).toReal /
                ((Measure.map T ((intIncrementLaw ν j).prod (intIncrementLaw ν k))) {b}).toReal)) := haux
    _ = (Measure.map F (intIncrementLaw ν m)).withDensity
          (fun f => ENNReal.ofReal (movingRatio ν m b r s (endValue s f))) := by
        rw [hFmap, hdens]

end Cor31

end LevyMaps
