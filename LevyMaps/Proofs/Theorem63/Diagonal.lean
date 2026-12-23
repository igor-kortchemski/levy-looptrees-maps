module

public import LevyMaps.Statements.MapLimitDefinitions

/-!
# Diagonal extraction of approximating maps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

private structure JointMapWitness (Q : ProbabilityMeasure (D 1 ℝ))
    (Λ : ProbabilityMeasure MapCode) where
  N : ℕ → ℕ
  μ : ∀ k, Measure (PointedMap (N k))
  hprob : ∀ k, IsProbabilityMeasure (μ k)
  r : ℕ → ℝ
  hN : StrictMono N
  hdep : ∀ k, DependsOnFaceDegrees (μ k)
  hrpos : ∀ k, 0 < r k
  hrtend : Tendsto r atTop atTop
  hbridge : Tendsto (fun k => @bridgePathLaw (N k) (μ k) (hprob k) (r k)) atTop (𝓝 Q)
  hcode : Tendsto (fun k => @mapCodeLaw (N k) (μ k) (hprob k) (r k)) atTop (𝓝 Λ)

private lemma jointMapWitness_exists {Q : ProbabilityMeasure (D 1 ℝ)}
    {Λ : ProbabilityMeasure MapCode} (h : HasJointMapApproximation Q Λ) :
    Nonempty (JointMapWitness Q Λ) := by
  classical
  rcases h with ⟨N, μ, hprob, r, hbody⟩
  have hbody' : StrictMono N ∧ (∀ k, DependsOnFaceDegrees (μ k)) ∧ (∀ k, 0 < r k) ∧
      Tendsto r atTop atTop ∧
      Tendsto (fun k => @bridgePathLaw (N k) (μ k) (hprob k) (r k)) atTop (𝓝 Q) ∧
      @IsJointMapLimit N μ hprob r id Λ := by
    simpa using hbody
  rcases hbody' with ⟨hN, hdep, hrpos, hrtend, hbridge, hjoint⟩
  have hcode : Tendsto (fun k => @mapCodeLaw (N k) (μ k) (hprob k) (r k)) atTop (𝓝 Λ) := by
    simpa using hjoint.2
  exact ⟨⟨N, μ, hprob, r, hN, hdep, hrpos, hrtend, hbridge, hcode⟩⟩

private lemma exists_index_four
    {M₁ M₂ : Type*} [PseudoMetricSpace M₁] [PseudoMetricSpace M₂]
    {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop)
    {P₁ : ℕ → M₁} {Q₁ : M₁} (hP₁ : Tendsto P₁ atTop (𝓝 Q₁))
    {P₂ : ℕ → M₂} {Q₂ : M₂} (hP₂ : Tendsto P₂ atTop (𝓝 Q₂))
    (b : ℕ) (c δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, b < n k ∧ c < r k ∧ dist (P₁ k) Q₁ < δ ∧ dist (P₂ k) Q₂ < δ := by
  have h1 : ∀ᶠ k in atTop, b < n k := hn.eventually (eventually_gt_atTop b)
  have h2 : ∀ᶠ k in atTop, c < r k := hr.eventually (eventually_gt_atTop c)
  have h3 : ∀ᶠ k in atTop, dist (P₁ k) Q₁ < δ := Metric.tendsto_nhds.mp hP₁ δ hδ
  have h4 : ∀ᶠ k in atTop, dist (P₂ k) Q₂ < δ := Metric.tendsto_nhds.mp hP₂ δ hδ
  exact (h1.and (h2.and (h3.and h4))).exists

private lemma tendsto_lpMeasure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace.SeparableSpace X]
    {a : ℕ → ProbabilityMeasure X} {L : ProbabilityMeasure X}
    (h : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun j => LevyProkhorov.ofMeasure (a j)) atTop
      (𝓝 (LevyProkhorov.ofMeasure L)) := by
  exact (LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)).continuous.tendsto L |>.comp h

private lemma tendsto_of_tendsto_lpMeasure {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace.SeparableSpace X]
    {a : ℕ → ProbabilityMeasure X} {L : ProbabilityMeasure X}
    (h : Tendsto (fun j => LevyProkhorov.ofMeasure (a j)) atTop
      (𝓝 (LevyProkhorov.ofMeasure L))) :
    Tendsto a atTop (𝓝 L) := by
  let e : ProbabilityMeasure X ≃ₜ LevyProkhorov (ProbabilityMeasure X) :=
    LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  have h' := (e.symm.continuous.tendsto (LevyProkhorov.ofMeasure L)).comp h
  simpa [e, LevyProkhorov.probabilityMeasureHomeomorph, Function.comp_def] using h'

private lemma tendsto_of_dist_tendsto_zero {M : Type*} [PseudoMetricSpace M]
    {a b : ℕ → M} {L : M} (hb : Tendsto b atTop (𝓝 L))
    (hclose : Tendsto (fun j => dist (a j) (b j)) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 L) := by
  have hbdist : Tendsto (fun j => dist (b j) L) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hb
  have hsum := hclose.add hbdist
  have hzero : Tendsto (fun j => dist (a j) L) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun j => dist_triangle (a j) (b j) L)
      (by simpa using hsum)
  exact tendsto_iff_dist_tendsto_zero.mpr hzero

private lemma tendsto_of_dist_sub_le {M : Type*} [PseudoMetricSpace M]
    {A B : ℕ → M} {L : M} (hB : Tendsto B atTop (𝓝 L))
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ n, dist (A n) (B n) ≤ δ n) :
    Tendsto A atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδε_abs : ∀ᶠ n in atTop, dist (δ n) 0 < ε / 2 :=
    Metric.tendsto_nhds.mp hδ (ε / 2) (half_pos hε)
  have hδε : ∀ᶠ n in atTop, δ n < ε / 2 :=
    hδε_abs.mono fun n hn => by
      have hn' : |δ n| < ε / 2 := by simpa [Real.dist_eq] using hn
      exact (le_abs_self _).trans_lt hn'
  have hBε : ∀ᶠ n in atTop, dist (B n) L < ε / 2 :=
    Metric.tendsto_nhds.mp hB (ε / 2) (half_pos hε)
  filter_upwards [hδε, hBε] with n hnδ hnB
  calc
    dist (A n) L ≤ dist (A n) (B n) + dist (B n) L := dist_triangle _ _ _
    _ ≤ δ n + dist (B n) L := by linarith [hclose n]
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

private lemma tendsto_of_lp_dist_tendsto_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace.SeparableSpace X]
    {a b : ℕ → ProbabilityMeasure X} {L : ProbabilityMeasure X}
    (hb : Tendsto b atTop (𝓝 L))
    (hclose : Tendsto (fun j => dist (LevyProkhorov.ofMeasure (a j))
      (LevyProkhorov.ofMeasure (b j))) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 L) := by
  have hbLP := tendsto_lpMeasure hb
  have haLP := tendsto_of_dist_tendsto_zero hbLP (by simpa [dist_comm] using hclose)
  exact tendsto_of_tendsto_lpMeasure haLP

private lemma tendsto_iff_of_lp_dist_tendsto_zero {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [TopologicalSpace.SeparableSpace X]
    {a b : ℕ → ProbabilityMeasure X} {L : ProbabilityMeasure X}
    (hclose : Tendsto (fun j => dist (LevyProkhorov.ofMeasure (a j))
      (LevyProkhorov.ofMeasure (b j))) atTop (𝓝 0)) :
    Tendsto a atTop (𝓝 L) ↔ Tendsto b atTop (𝓝 L) :=
  ⟨fun ha => tendsto_of_lp_dist_tendsto_zero ha (by simpa [dist_comm] using hclose),
    fun hb => tendsto_of_lp_dist_tendsto_zero hb hclose⟩

/-- A diagonal sequence of maps approximates a convergent sequence of bridge laws and has the same joint limits as the given laws. -/
theorem exists_mapApproximation_diagonal
    (Q : ℕ → ProbabilityMeasure (D 1 ℝ)) (Q' : ProbabilityMeasure (D 1 ℝ))
    (Λ : ℕ → ProbabilityMeasure MapCode) (hQ : Tendsto Q atTop (𝓝 Q'))
    (hΛ : ∀ j, HasJointMapApproximation (Q j) (Λ j)) :
    ∃ (N : ℕ → ℕ) (μ : ∀ j, Measure (PointedMap (N j)))
      (hprob : ∀ j, IsProbabilityMeasure (μ j)) (r : ℕ → ℝ),
      letI _diagonalProbability := hprob
      StrictMono N ∧ (∀ j, DependsOnFaceDegrees (μ j)) ∧ (∀ j, 0 < r j) ∧
      Tendsto r atTop atTop ∧ Tendsto (fun j => bridgePathLaw (μ j) (r j)) atTop (𝓝 Q') ∧
      ∀ (φ : ℕ → ℕ) (Λ' : ProbabilityMeasure MapCode), StrictMono φ →
        (IsJointMapLimit μ r φ Λ' ↔ Tendsto (Λ ∘ φ) atTop (𝓝 Λ')) := by
  classical
  let W : ∀ j, JointMapWitness (Q j) (Λ j) :=
    fun j => Classical.choice (jointMapWitness_exists (hΛ j))
  have hExists : ∀ j (b : ℕ), ∃ k : ℕ,
      b < (W j).N k ∧ ((j : ℝ) + 1 < (W j).r k) ∧
      dist (LevyProkhorov.ofMeasure
          (@bridgePathLaw ((W j).N k) ((W j).μ k) ((W j).hprob k) ((W j).r k)))
        (LevyProkhorov.ofMeasure (Q j)) < 1 / ((j : ℝ) + 1) ∧
      dist (LevyProkhorov.ofMeasure
          (@mapCodeLaw ((W j).N k) ((W j).μ k) ((W j).hprob k) ((W j).r k)))
        (LevyProkhorov.ofMeasure (Λ j)) < 1 / ((j : ℝ) + 1) := by
    intro j b
    have hNtop : Tendsto (W j).N atTop atTop := (W j).hN.tendsto_atTop
    have hrtop : Tendsto (W j).r atTop atTop := (W j).hrtend
    have hBT : Tendsto (fun k => LevyProkhorov.ofMeasure
        (@bridgePathLaw ((W j).N k) ((W j).μ k) ((W j).hprob k) ((W j).r k)))
        atTop (𝓝 (LevyProkhorov.ofMeasure (Q j))) := tendsto_lpMeasure (W j).hbridge
    have hCT : Tendsto (fun k => LevyProkhorov.ofMeasure
        (@mapCodeLaw ((W j).N k) ((W j).μ k) ((W j).hprob k) ((W j).r k)))
        atTop (𝓝 (LevyProkhorov.ofMeasure (Λ j))) := tendsto_lpMeasure (W j).hcode
    exact exists_index_four hNtop hrtop hBT hCT b ((j : ℝ) + 1)
      (1 / ((j : ℝ) + 1)) (by positivity)
  let step : ℕ → ℕ → ℕ := fun j b => Classical.choose (hExists j b)
  have hstep : ∀ j b, b < (W j).N (step j b) ∧ ((j : ℝ) + 1 < (W j).r (step j b)) ∧
      dist (LevyProkhorov.ofMeasure
          (@bridgePathLaw ((W j).N (step j b)) ((W j).μ (step j b))
            ((W j).hprob (step j b)) ((W j).r (step j b))))
        (LevyProkhorov.ofMeasure (Q j)) < 1 / ((j : ℝ) + 1) ∧
      dist (LevyProkhorov.ofMeasure
          (@mapCodeLaw ((W j).N (step j b)) ((W j).μ (step j b))
            ((W j).hprob (step j b)) ((W j).r (step j b))))
        (LevyProkhorov.ofMeasure (Λ j)) < 1 / ((j : ℝ) + 1) :=
    fun j b => Classical.choose_spec (hExists j b)
  let diag : ℕ → ℕ × ℕ := fun j =>
    Nat.rec (motive := fun _ => ℕ × ℕ)
      (step 0 0, (W 0).N (step 0 0))
      (fun i prev => (step (i + 1) prev.2, (W (i + 1)).N (step (i + 1) prev.2))) j
  let k : ℕ → ℕ := fun j => (diag j).1
  let N : ℕ → ℕ := fun j => (W j).N (k j)
  let μ : ∀ j, Measure (PointedMap (N j)) := fun j => (W j).μ (k j)
  let hprob : ∀ j, IsProbabilityMeasure (μ j) := fun j => (W j).hprob (k j)
  let r : ℕ → ℝ := fun j => (W j).r (k j)
  have hdiagN : ∀ j, (diag j).2 = N j := by
    intro j
    cases j with
    | zero => rfl
    | succ j => rfl
  have hStrictN : StrictMono N := by
    apply strictMono_nat_of_lt_succ
    intro j
    have h := (hstep (j + 1) (diag j).2).1
    calc
      N j = (diag j).2 := (hdiagN j).symm
      _ < (W (j + 1)).N (step (j + 1) (diag j).2) := h
      _ = N (j + 1) := rfl
  have hrow : ∀ j : ℕ, (((j : ℕ) : ℝ) + 1 < r j) ∧
      dist (LevyProkhorov.ofMeasure
          (@bridgePathLaw (N j) (μ j) (hprob j) (r j)))
        (LevyProkhorov.ofMeasure (Q j)) < 1 / ((j : ℝ) + 1) ∧
      dist (LevyProkhorov.ofMeasure
          (@mapCodeLaw (N j) (μ j) (hprob j) (r j)))
        (LevyProkhorov.ofMeasure (Λ j)) < 1 / ((j : ℝ) + 1) := by
    intro j
    cases j with
    | zero =>
      simpa [N, μ, hprob, r, k, diag] using (hstep 0 0).2
    | succ j =>
      simpa [N, μ, hprob, r, k, diag] using (hstep (j + 1) (diag j).2).2
  have hδ : Tendsto (fun j : ℕ => (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hrtend : Tendsto r atTop atTop := by
    have hnat : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
    exact tendsto_atTop_mono (fun j => (hrow j).1.le) hnat
  have hbridgeTend : Tendsto (fun j => bridgePathLaw (μ j) (r j)) atTop (𝓝 Q') := by
    let B : ℕ → LevyProkhorov (ProbabilityMeasure (D 1 ℝ)) :=
      fun j => LevyProkhorov.ofMeasure (Q j)
    let A : ℕ → LevyProkhorov (ProbabilityMeasure (D 1 ℝ)) :=
      fun j => LevyProkhorov.ofMeasure (bridgePathLaw (μ j) (r j))
    have hB : Tendsto B atTop (𝓝 (LevyProkhorov.ofMeasure Q')) := tendsto_lpMeasure hQ
    have hclose : ∀ j, dist (A j) (B j) ≤ 1 / ((j : ℝ) + 1) := fun j => by
      simpa [A, B] using (hrow j).2.1.le
    have hA : Tendsto A atTop (𝓝 (LevyProkhorov.ofMeasure Q')) :=
      tendsto_of_dist_sub_le hB hδ hclose
    exact tendsto_of_tendsto_lpMeasure (by simpa [A] using hA)
  have hcodeClose : Tendsto (fun j =>
      dist (LevyProkhorov.ofMeasure (mapCodeLaw (μ j) (r j)))
        (LevyProkhorov.ofMeasure (Λ j))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg)
      (fun j => by simpa using (hrow j).2.2.le) hδ
  refine ⟨N, μ, hprob, r, ?_⟩
  refine ⟨hStrictN, fun j => (W j).hdep (k j), fun j => (W j).hrpos (k j), hrtend,
    hbridgeTend, ?_⟩
  intro φ Λ' hφ
  have hcloseφ : Tendsto (fun j =>
      dist (LevyProkhorov.ofMeasure (mapCodeLaw (μ (φ j)) (r (φ j))))
        (LevyProkhorov.ofMeasure (Λ (φ j)))) atTop (𝓝 0) :=
    hcodeClose.comp hφ.tendsto_atTop
  have hiff := tendsto_iff_of_lp_dist_tendsto_zero
    (a := fun j => mapCodeLaw (μ (φ j)) (r (φ j))) (b := Λ ∘ φ) (L := Λ') hcloseφ
  constructor
  · intro hJ
    exact hiff.mp hJ.2
  · intro hT
    exact ⟨hφ, hiff.mpr hT⟩

end LevyMaps
