module

public import LevyMaps.Proofs.Theorem12.RotatedCutoff
public import LevyMaps.Proofs.Levy.CutoffConvergence
public import LevyMaps.Proofs.Levy.JumpSizes
public import LevyMaps.Proofs.Looptree.CutoffMovingTimes
public import BGW.Skorokhod.JumpEnumeration
public import BGW.Skorokhod.StepApprox

/-!
# Convergence of the codes of random words at uniform times
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval

instance instIsProbabilityMeasureArrangedLaw {n : ℕ} (ν : Measure (Fin n → ℕ)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (arrangedLaw ν) := by
  unfold arrangedLaw
  infer_instance

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]

private abbrev wordCodesLimitTimeLaw (q : ℕ) : Measure (Fin q → I × I) :=
  Measure.pi fun _ : Fin q => (volume : Measure (I × I))

private instance wordCodesLimitTimeLawProbability (q : ℕ) :
    IsProbabilityMeasure (wordCodesLimitTimeLaw q) := by
  unfold wordCodesLimitTimeLaw
  infer_instance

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

private noncomputable def wordCutoffCode (n : ℕ) (r : ℝ) (k : ℕ → ℕ)
    (c : ℝ → ℝ → ℝ) (a ε : ℝ) (s t : ℕ) : ℝ :=
  (∑ i ∈ Finset.range n,
    if ε < ((k i : ℝ) - 1) / r then
      c |(wordResidual k i s : ℝ) / r - (wordResidual k i t : ℝ) / r|
          (((k i : ℝ) - 1) / r) -
        a * |(wordResidual k i s : ℝ) / r - (wordResidual k i t : ℝ) / r|
    else 0) +
  a * (((wordWalk k s : ℝ) / r) -
        max (((wordInf k 0 s : ℝ) / r)) (((wordInf k s t : ℝ) / r)) +
        (((wordWalk k t : ℝ) / r) - ((wordInf k s t : ℝ) / r)))

private lemma cutoffCode_wordPath_eq (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ)
    (c : ℝ → ℝ → ℝ) (a ε : ℝ) (hε : 0 < ε) {s t : I} (hst : s ≤ t) :
    cutoffCode c a ε (wordPath n r k) s t =
      wordCutoffCode n r k c a ε ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ := by
  classical
  let F : ℝ × ℝ × ℝ → ℝ := fun x =>
    c |x.1 - x.2.1| x.2.2 - a * |x.1 - x.2.1|
  have htsum := tsum_largeJumps_wordPath (n := n) (r := r) hr k hε F s t
  have htsum' :
      (∑' u : I, if ε < wordPath n r k u - Function.leftLim (wordPath n r k) u then
        c |residual (wordPath n r k) u s - residual (wordPath n r k) u t|
            (wordPath n r k u - Function.leftLim (wordPath n r k) u) -
          a * |residual (wordPath n r k) u s - residual (wordPath n r k) u t|
        else 0) =
      (∑ i ∈ Finset.range n,
        if ε < ((k i : ℝ) - 1) / r then
          c |(wordResidual k i ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / r -
                (wordResidual k i ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r|
              (((k i : ℝ) - 1) / r) -
            a * |(wordResidual k i ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / r -
                (wordResidual k i ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r|
        else 0) := by
    simpa [F] using htsum
  have hph : pathHeight (wordPath n r k) s t =
      (((wordWalk k ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / r) -
        max (((wordInf k 0 ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / r))
          (((wordInf k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r)) +
        (((wordWalk k ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r) -
          ((wordInf k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r))) := by
    unfold pathHeight
    rw [pathInf_wordPath n hr k (s := (0 : I)) (t := s) bot_le,
      pathInf_wordPath n hr k (s := s) (t := t) hst]
    have hzero : ⌊(n : ℝ) * ((0 : I) : ℝ)⌋₊ = 0 := by simp
    simp [wordPath]
  unfold cutoffCode wordCutoffCode
  rw [htsum', hph]

private lemma measurable_pathCutoffCode_wordPath (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ)
    {ε : ℝ} (hε : 0 < ε) (b : Fin 2) :
    Measurable (fun z : I × I => pathCutoffCode ε (wordPath n r k) b z) := by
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
  let c : Fin 2 → ℝ → ℝ → ℝ := fun b => if b = 0 then distCost else varCost
  let a : Fin 2 → ℝ := fun b => if b = 0 then (1 / 2 : ℝ) else (1 / 3 : ℝ)
  let Φ : ℕ × ℕ → ℝ := fun p => wordCutoffCode n r k (c b) (a b) ε p.1 p.2
  have hΦ : Measurable Φ := measurable_of_countable Φ
  have hEq : (fun z : I × I => pathCutoffCode ε (wordPath n r k) b z) = Φ ∘ ψ := by
    funext z
    have hst : min z.1 z.2 ≤ max z.1 z.2 := min_le_max
    by_cases hb : b = 0
    · subst b
      simpa [pathCutoffCode, ψ, c, a, Φ] using
        (cutoffCode_wordPath_eq n hr k distCost (1 / 2) ε hε hst)
    · simpa [pathCutoffCode, hb, ψ, c, a, Φ] using
        (cutoffCode_wordPath_eq n hr k varCost (1 / 3) ε hε hst)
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

private lemma continuousAt_of_leftLim_eq {p : D 1 ℝ} {t : I}
    (hp : Function.leftLim p t = p t) : ContinuousAt p t := by
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · show Tendsto p (𝓝[<] t) (𝓝 (p t))
    simpa [hp] using (isCadlag p).tendsto_nhdsLT_leftLim t
  · exact (isCadlag p).isRightContinuous t

private lemma tendsto_probabilityMeasure_prod_right
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {α β : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    [PseudoMetricSpace β] [MeasurableSpace β] [OpensMeasurableSpace β]
    [SecondCountableTopologyEither α β]
    {P : ι → ProbabilityMeasure α} {P₀ : ProbabilityMeasure α}
    (R : Measure β) [IsProbabilityMeasure R]
    (hP : Tendsto P l (𝓝 P₀)) :
    Tendsto (fun i => (⟨(P i : Measure α).prod R, inferInstance⟩ : ProbabilityMeasure (α × β)))
      l (@nhds (ProbabilityMeasure (α × β)) ProbabilityMeasure.instTopologicalSpace
        ⟨(P₀ : Measure α).prod R, inferInstance⟩) := by
  classical
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro H hH_bounded hH_lip
  obtain ⟨C, hC⟩ := hH_bounded
  obtain ⟨L, hL⟩ := hH_lip
  let a : α × β := ((nonempty_of_isProbabilityMeasure (P₀ : Measure α)).some,
    (nonempty_of_isProbabilityMeasure R).some)
  let B : ℝ := max (|H a| + C) 0
  have hB_nonneg : 0 ≤ B := le_max_right _ _
  have hH_bound : ∀ z : α × β, ‖H z‖ ≤ B := by
    intro z
    have h1 : |H z| ≤ |H a| + C := by
      have hdist : dist (H z) (H a) ≤ C := hC z a
      rw [Real.dist_eq] at hdist
      have htri := abs_sub_abs_le_abs_sub (H z) (H a)
      linarith
    have h2 : |H z| ≤ B := le_trans h1 (le_max_left _ _)
    simpa [Real.norm_eq_abs] using h2
  have hH_integrable_prod : ∀ i, Integrable H ((P i : Measure α).prod R) := by
    intro i
    refine Integrable.mono' (integrable_const B) hL.continuous.aestronglyMeasurable ?_
    filter_upwards with z
    simpa [hB_nonneg] using hH_bound z
  have hH_integrable_slice : ∀ x : α, Integrable (fun y => H (x, y)) R := by
    intro x
    refine Integrable.mono' (integrable_const B) (hL.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable ?_
    filter_upwards with y
    simpa [hB_nonneg] using hH_bound (x, y)
  let g : α → ℝ := fun x => ∫ y, H (x, y) ∂R
  have hg_bound : ∃ C : ℝ, ∀ x x', dist (g x) (g x') ≤ C := by
    refine ⟨max C 0, fun x x' => ?_⟩
    have hdiff : g x - g x' = ∫ y, (H (x, y) - H (x', y)) ∂R := by
      simp only [g]
      rw [integral_sub (hH_integrable_slice x) (hH_integrable_slice x')]
    have h1 : |g x - g x'| ≤ ∫ y, |H (x, y) - H (x', y)| ∂R := by
      rw [hdiff]
      simpa using abs_integral_le_integral_abs
    have h2 : (∫ y, |H (x, y) - H (x', y)| ∂R) ≤ C := by
      calc
        (∫ y, |H (x, y) - H (x', y)| ∂R)
            ≤ ∫ _ : β, C ∂R := by
              refine integral_mono ?_ (integrable_const C) ?_
              · exact (hH_integrable_slice x).sub (hH_integrable_slice x') |>.abs
              · intro y
                have hd := hC (x, y) (x', y)
                rwa [Real.dist_eq] at hd
        _ = C := by simp
    have h3 : |g x - g x'| ≤ max C 0 := le_trans h1 (le_trans h2 (le_max_left _ _))
    simpa [Real.dist_eq] using h3
  have hg_lip : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    have hdiff : g x - g x' = ∫ y, (H (x, y) - H (x', y)) ∂R := by
      simp only [g]
      rw [integral_sub (hH_integrable_slice x) (hH_integrable_slice x')]
    have h1 : |g x - g x'| ≤ ∫ y, |H (x, y) - H (x', y)| ∂R := by
      rw [hdiff]
      simpa using abs_integral_le_integral_abs
    have h2 : (∫ y, |H (x, y) - H (x', y)| ∂R) ≤ (L : ℝ) * dist x x' := by
      calc
        (∫ y, |H (x, y) - H (x', y)| ∂R)
            ≤ ∫ _ : β, ((L : ℝ) * dist x x') ∂R := by
              refine integral_mono ?_ (integrable_const _) ?_
              · exact (hH_integrable_slice x).sub (hH_integrable_slice x') |>.abs
              · intro y
                have hd := hL.dist_le_mul (x, y) (x', y)
                have hdist : dist (x, y) (x', y) = dist x x' := by simp
                rw [hdist] at hd
                rwa [Real.dist_eq] at hd
        _ = (L : ℝ) * dist x x' := by simp
    simpa [Real.dist_eq] using h1.trans h2
  have hlim := (tendsto_iff_forall_lipschitz_integral_tendsto.mp hP) g hg_bound ⟨L, hg_lip⟩
  have hprod_eq : ∀ i,
      (∫ z, H z ∂(⟨(P i : Measure α).prod R, inferInstance⟩ : ProbabilityMeasure (α × β)))
        = ∫ x, g x ∂(P i : Measure α) := by
    intro i
    change ∫ z, H z ∂((P i : Measure α).prod R) = ∫ x, g x ∂(P i : Measure α)
    exact integral_prod H (hH_integrable_prod i)
  have hprod_eq₀ :
      (∫ z, H z ∂(⟨(P₀ : Measure α).prod R, inferInstance⟩ : ProbabilityMeasure (α × β)))
        = ∫ x, g x ∂(P₀ : Measure α) := by
    change ∫ z, H z ∂((P₀ : Measure α).prod R) = ∫ x, g x ∂(P₀ : Measure α)
    exact integral_prod H (by
      refine Integrable.mono' (integrable_const B) hL.continuous.aestronglyMeasurable ?_
      filter_upwards with z
      simpa [hB_nonneg] using hH_bound z)
  simpa [hprod_eq, hprod_eq₀] using hlim

private lemma measurable_final_wordCode (N : ℕ → ℕ) (r : ℕ → ℝ)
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

private theorem tendstoInDistribution_wordCode_of_pos_gen (hr : Tendsto r atTop atTop)
    (hrpos : ∀ j, 0 < r j)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (β : Fin 2 → Fin 2)
    (hdeg : (∃ b : Fin 2, β b = 0) → ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      ∀ j, ∀ᵐ x ∂ν j, ∀ i, x i ≤ 1 ∨ d j ≤ x i)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q) (q : ℕ) :
    TendstoInDistribution
      (fun j (w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I)) =>
        (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2,
          fun (b : Fin 2) (i : Fin q) => wordCode (N j) (r j) (rotatedWord (m j) w.1) (β b) (w.2 i))) atTop
      (fun w : D 1 ℝ × (Fin q → I × I) =>
        (w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode w.1 (β b) (w.2 i)))
      (fun j => (arrangedLaw (ν j)).prod (Measure.pi fun _ => volume)) (Q.prod (Measure.pi fun _ => volume)) := by
  classical
  let F : ∀ j, (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I)) →
      D 1 ℝ × (Fin q → I × I) := fun j w =>
    (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2)
  let C : ∀ j, (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I)) →
      Fin 2 × Fin q → ℝ := fun j w jj =>
    wordCode (N j) (r j) (rotatedWord (m j) w.1) (β jj.1) (w.2 jj.2)
  let G : ℝ → (D 1 ℝ × (Fin q → I × I)) → (Fin 2 × Fin q → ℝ) := fun ε f jj =>
    pathCutoffCode ε f.1 (β jj.1) (f.2 jj.2)
  let G₀ : (D 1 ℝ × (Fin q → I × I)) → (Fin 2 × Fin q → ℝ) := fun f jj =>
    pathCode f.1 (β jj.1) (f.2 jj.2)
  let Sjump : Set ℝ :=
    {ε | 0 < ε ∧ Q {f : D 1 ℝ | ∃ t : I, f t - Function.leftLim f t = ε} ≠ 0}
  have hS_countable : Sjump.Countable := by
    simpa [Sjump] using countable_setOf_measure_jumpSize_ne_zero Q
  have hF : TendstoInDistribution F atTop (fun f : D 1 ℝ × (Fin q → I × I) => f)
      (fun j => (arrangedLaw (ν j)).prod (wordCodesLimitTimeLaw q))
      (Q.prod (wordCodesLimitTimeLaw q)) := by
    have hmap_eq (j : ℕ) :
        (((arrangedLaw (ν j)).prod (wordCodesLimitTimeLaw q)).map (F j)) =
          ((arrangedLaw (ν j)).map
            (fun ω => wordPath (N j) (r j) (rotatedWord (m j) ω))).prod
            (wordCodesLimitTimeLaw q) := by
      have h1 := Measure.map_prod_map_of_aemeasurable
        (μa := arrangedLaw (ν j))
        (μc := wordCodesLimitTimeLaw q)
        (f := fun ω => wordPath (N j) (r j) (rotatedWord (m j) ω))
        (g := id)
        (hpath.forall_aemeasurable j) aemeasurable_id
      rw [Measure.map_id] at h1
      have hFmap : Prod.map (fun ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) id = F j := by
        funext w
        rfl
      rw [hFmap] at h1
      exact h1.symm
    have hprod_lim := tendsto_probabilityMeasure_prod_right
      (α := D 1 ℝ) (β := Fin q → I × I)
      (R := wordCodesLimitTimeLaw q)
      (hP := hpath.tendsto)
    refine ⟨?_, ?_, ?_⟩
    · intro j
      exact (measurable_of_countable (fun ω : (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)) =>
        wordPath (N j) (r j) (rotatedWord (m j) ω))).comp measurable_fst |>.prodMk measurable_snd |>.aemeasurable
    · exact aemeasurable_id
    · have hsrc :
          (fun i : ℕ => (((arrangedLaw (ν i)).prod (wordCodesLimitTimeLaw q)).map (F i)).toProbabilityMeasure) =
          (fun i : ℕ => (((arrangedLaw (ν i)).map
              (fun ω => wordPath (N i) (r i) (rotatedWord (m i) ω))).prod
              (wordCodesLimitTimeLaw q)).toProbabilityMeasure) := by
        funext i
        exact Subtype.ext (hmap_eq i)
      have htgt :
          (((Q.prod (wordCodesLimitTimeLaw q)).map
              (fun f : D 1 ℝ × (Fin q → I × I) => f)).toProbabilityMeasure) =
          (((Q.map id).prod (wordCodesLimitTimeLaw q)).toProbabilityMeasure) := by
        exact Subtype.ext (by simp [Measure.map_id])
      change Tendsto (fun i : ℕ =>
        (((arrangedLaw (ν i)).prod (wordCodesLimitTimeLaw q)).map (F i)).toProbabilityMeasure) atTop
        (𝓝 (((Q.prod (wordCodesLimitTimeLaw q)).map
          (fun f : D 1 ℝ × (Fin q → I × I) => f)).toProbabilityMeasure))
      rw [hsrc, htgt]
      exact hprod_lim
  have hC : ∀ j, AEMeasurable (C j)
      ((arrangedLaw (ν j)).prod (wordCodesLimitTimeLaw q)) := by
    intro j
    have hmeas : Measurable (C j) := by
      apply measurable_from_prod_countable_right
      intro x
      rw [measurable_pi_iff]
      intro jj
      exact (measurable_wordCode_fixed (N j) (r j) (rotatedWord (m j) x) (β jj.1)).comp
        ((continuous_apply jj.2).measurable)
    exact hmeas.aemeasurable
  have hGm : ∀ ε > 0, ∀ j, AEMeasurable (G ε)
      (((arrangedLaw (ν j)).prod (wordCodesLimitTimeLaw q)).map (F j)) := by
    intro ε hε j
    let Xj : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) → D 1 ℝ := fun ω =>
      wordPath (N j) (r j) (rotatedWord (m j) ω)
    let Srange : Set (D 1 ℝ) := Set.range Xj
    have hSrange_count : Srange.Countable := Set.countable_range Xj
    have hfib : ∀ p ∈ Srange, Measurable (fun z : Fin q → I × I =>
        (fun jj : Fin 2 × Fin q => pathCutoffCode ε p (β jj.1) (z jj.2))) := by
      rintro p ⟨ω, rfl⟩
      rw [measurable_pi_iff]
      intro jj
      exact (measurable_pathCutoffCode_wordPath (N j) (hrpos j) (rotatedWord (m j) ω) hε (β jj.1)).comp
        ((continuous_apply jj.2).measurable)
    let Gext : D 1 ℝ × (Fin q → I × I) → (Fin 2 × Fin q → ℝ) := fun y =>
      if y.1 ∈ Srange then G ε y else 0
    have hGext_meas : Measurable Gext := by
      have h := measurable_ite_of_countable_set (S := Srange) hSrange_count
        (f := fun (p : D 1 ℝ) (z : Fin q → I × I) => G ε (p, z))
        (by
          intro p hp
          simpa [G] using hfib p hp)
      simpa [Gext] using h
    have hXj_meas : Measurable Xj := measurable_of_countable Xj
    have hFj_meas : Measurable (F j) :=
      (hXj_meas.comp measurable_fst).prodMk measurable_snd
    have hnull : (((arrangedLaw (ν j)).prod
          (wordCodesLimitTimeLaw q)).map (F j))
        (Srange ×ˢ Set.univ)ᶜ = 0 := by
      rw [Measure.map_apply hFj_meas (hSrange_count.measurableSet.prod MeasurableSet.univ).compl]
      have hempty : (F j) ⁻¹' (Srange ×ˢ Set.univ)ᶜ = ∅ := by
        ext w
        simp [F, Srange, Xj]
      rw [hempty, measure_empty]
    have hGext_ae : G ε =ᵐ[
        (((arrangedLaw (ν j)).prod (wordCodesLimitTimeLaw q)).map (F j))]
        Gext := by
      have hTae : (Srange ×ˢ (Set.univ : Set (Fin q → I × I))) ∈
          ae (((arrangedLaw (ν j)).prod
            (wordCodesLimitTimeLaw q)).map (F j)) :=
        mem_ae_iff.mpr hnull
      filter_upwards [hTae] with y hy
      have hy1 : y.1 ∈ Srange := hy.1
      simp [Gext, hy1]
    exact (hGext_meas.aemeasurable).congr hGext_ae.symm
  have hGc : ∀ ε > 0, ε ∉ Sjump → ∀ᵐ f ∂(Q.prod (wordCodesLimitTimeLaw q)),
      ContinuousAt (G ε) f := by
    intro ε hε hεS
    let Sbad : Set (D 1 ℝ) := {p | ∃ t : I, p t - Function.leftLim p t = ε}
    have hQnull : Q Sbad = 0 := by
      by_contra hne
      exact hεS ⟨hε, hne⟩
    have hNoEq : ∀ᵐ f ∂(Q.prod (wordCodesLimitTimeLaw q)),
        ∀ t : I, f.1 t - Function.leftLim f.1 t ≠ ε := by
      have hQae : ∀ᵐ p : D 1 ℝ ∂Q, ¬ ∃ t : I, p t - Function.leftLim p t = ε :=
        compl_mem_ae_iff.mpr hQnull
      have hprod := (measurePreserving_fst (μ := Q)
        (ν := wordCodesLimitTimeLaw q)).quasiMeasurePreserving.ae hQae
      filter_upwards [hprod] with f hf t ht
      exact hf ⟨t, ht⟩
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
    have hBig_ae : ∀ n i, ∀ᵐ f ∂(Q.prod (wordCodesLimitTimeLaw q)),
        f ∉ Big n i := by
      intro n i
      apply (Measure.ae_prod_iff_ae_ae (hBig_meas n i).compl).mpr
      refine Eventually.of_forall fun p => ?_
      let J : Set I := {t : I | 1 / ((n : ℝ) + 1) < dist (Function.leftLim p t) (p t)}
      have hJfin : J.Finite := finite_setOf_jump_gt p (by positivity)
      have hJzero : (volume : Measure I) J = 0 := hJfin.measure_zero volume
      have hfstAE : ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 ∉ J := by
        have hmp : MeasurePreserving Prod.fst (volume : Measure (I × I)) (volume : Measure I) :=
          measurePreserving_fst
        exact hmp.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hJzero)
      have hsndAE : ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.2 ∉ J := by
        have hmp : MeasurePreserving Prod.snd (volume : Measure (I × I)) (volume : Measure I) :=
          measurePreserving_snd
        exact hmp.quasiMeasurePreserving.ae (measure_eq_zero_iff_ae_notMem.mp hJzero)
      have hqAE : ∀ᵐ q : I × I ∂(volume : Measure (I × I)), q.1 ∉ J ∧ q.2 ∉ J :=
        hfstAE.and hsndAE
      have hzAE := (measurePreserving_eval
        (fun _ : Fin q => (volume : Measure (I × I))) i).quasiMeasurePreserving.ae hqAE
      filter_upwards [hzAE] with z hz
      simpa [Big, J] using hz
    have hBig : ∀ᵐ f ∂(Q.prod (wordCodesLimitTimeLaw q)),
        ∀ n i, f ∉ Big n i := by
      have hAll := ae_all_iff.mpr (fun ni : ℕ × Fin q => hBig_ae ni.1 ni.2)
      filter_upwards [hAll] with f hf n i
      exact hf (n, i)
    filter_upwards [hNoEq, hBig] with f hNoEq hBig
    rw [continuousAt_pi]
    intro jj
    rcases jj with ⟨b, i⟩
    have hcont_i1 : ContinuousAt f.1 (f.2 i).1 := by
      apply continuousAt_of_leftLim_eq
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
      have hmem : f ∈ Big n i := by
        change 1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 i).1) (f.1 (f.2 i).1) ∨
          1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 i).2) (f.1 (f.2 i).2)
        exact Or.inl hlt
      exact hBig n i hmem
    have hcont_i2 : ContinuousAt f.1 (f.2 i).2 := by
      apply continuousAt_of_leftLim_eq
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
      have hmem : f ∈ Big n i := by
        change 1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 i).1) (f.1 (f.2 i).1) ∨
          1 / ((n : ℝ) + 1) < dist (Function.leftLim f.1 (f.2 i).2) (f.1 (f.2 i).2)
        exact Or.inr hlt
      exact hBig n i hmem
    have hmap : ContinuousAt (fun y : D 1 ℝ × (Fin q → I × I) =>
        (y.1, (y.2 i).1, (y.2 i).2)) f := by
      fun_prop
    by_cases hb : β b = 0
    · have hcc : ContinuousAt (fun p : D 1 ℝ × I × I =>
          cutoffCode distCost (1 / 2) ε p.1 (min p.2.1 p.2.2) (max p.2.1 p.2.2))
          (f.1, (f.2 i).1, (f.2 i).2) :=
        continuousAt_cutoffCode_dist (f := f.1) (s := (f.2 i).1) (t := (f.2 i).2)
          hcont_i1 hcont_i2 hε hNoEq (1 / 2 : ℝ)
      have hcomp := hcc.comp (f := fun y : D 1 ℝ × (Fin q → I × I) =>
        (y.1, (y.2 i).1, (y.2 i).2)) (x := f) hmap
      simpa [G, Function.comp_def, pathCutoffCode, hb] using hcomp
    · have hcc : ContinuousAt (fun p : D 1 ℝ × I × I =>
          cutoffCode varCost (1 / 3) ε p.1 (min p.2.1 p.2.2) (max p.2.1 p.2.2))
          (f.1, (f.2 i).1, (f.2 i).2) :=
        continuousAt_cutoffCode_var (f := f.1) (s := (f.2 i).1) (t := (f.2 i).2)
          hcont_i1 hcont_i2 hε hNoEq (1 / 3 : ℝ)
      have hcomp := hcc.comp (f := fun y : D 1 ℝ × (Fin q → I × I) =>
        (y.1, (y.2 i).1, (y.2 i).2)) (x := f) hmap
      simpa [G, Function.comp_def, pathCutoffCode, hb] using hcomp
  have hG : ∀ᵐ f ∂(Q.prod (wordCodesLimitTimeLaw q)),
      Tendsto (fun ε => G ε f) (𝓝[>] 0) (𝓝 (G₀ f)) := by
    have hNoNeg : ∀ᵐ f ∂(Q.prod (wordCodesLimitTimeLaw q)),
        NoNegJump f.1 :=
      (measurePreserving_fst (μ := Q)
        (ν := wordCodesLimitTimeLaw q)).quasiMeasurePreserving.ae hjump
    filter_upwards [hNoNeg] with f hf
    rw [tendsto_pi_nhds]
    intro jj
    rcases jj with ⟨b, i⟩
    let s : I := min (f.2 i).1 (f.2 i).2
    let t : I := max (f.2 i).1 (f.2 i).2
    have hst : s ≤ t := min_le_max
    by_cases hb : β b = 0
    · have hlim := NoNegJump.tendsto_cutoffCode_dist (f := f.1) (s := s) (t := t) hf hst (1 / 2 : ℝ)
      simpa [G, G₀, pathCutoffCode, pathCode, hb, s, t] using hlim
    · have hlim := NoNegJump.tendsto_cutoffCode_var (f := f.1) (s := s) (t := t) hf hst (1 / 3 : ℝ)
      simpa [G, G₀, pathCutoffCode, pathCode, hb, s, t] using hlim
  have hclose : ∀ jj : Fin 2 × Fin q, ∀ l > 0, ∀ η > 0,
      ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ n in atTop,
        ((arrangedLaw (ν n)).prod (wordCodesLimitTimeLaw q))
          {w | l < |C n w jj - G ε (F n w) jj|} ≤ ENNReal.ofReal η := by
    rintro ⟨b, i⟩ l hl η hη
    have hbound_exists : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ n in atTop,
        ((arrangedLaw (ν n)).prod (volume : Measure (I × I)))
          {w | l < |wordCode (N n) (r n) (rotatedWord (m n) w.1) (β b) w.2 -
                 pathCutoffCode ε (wordPath (N n) (r n) (rotatedWord (m n) w.1)) (β b) w.2|}
          ≤ ENNReal.ofReal η := by
      by_cases hb : β b = 0
      · obtain ⟨d, hd, hdeg'⟩ := hdeg ⟨b, hb⟩
        exact exists_eventually_measure_wordCode_sub_le (N := N) (r := r) (ν := ν) hr hsum hbdd
          hd hdeg' (m := m) (β b) hl hη
      · have hb1 : β b = 1 := Fin.eq_one_of_ne_zero (β b) hb
        have hnew := exists_eventually_measure_wordCode_one_sub_le (N := N) (r := r) (ν := ν)
          hr hsum hbdd (m := m) hl hη
        simpa [hb1] using hnew
    obtain ⟨ε₀, hε₀, hbound⟩ := hbound_exists
    refine ⟨ε₀, hε₀, fun ε hε0 hεε => ?_⟩
    filter_upwards [hbound ε hε0 hεε] with n hn
    let T : (((Fin (N n) → ℕ) × Equiv.Perm (Fin (N n))) × (Fin q → I × I)) →
        (((Fin (N n) → ℕ) × Equiv.Perm (Fin (N n))) × (I × I)) := fun w => (w.1, w.2 i)
    have hT : MeasurePreserving T
        ((arrangedLaw (ν n)).prod (wordCodesLimitTimeLaw q))
        ((arrangedLaw (ν n)).prod (volume : Measure (I × I))) :=
      (MeasurePreserving.id (arrangedLaw (ν n))).prod
        (measurePreserving_eval (fun _ : Fin q => (volume : Measure (I × I))) i)
    let S : Set (((Fin (N n) → ℕ) × Equiv.Perm (Fin (N n))) × (I × I)) :=
      {w | l < |wordCode (N n) (r n) (rotatedWord (m n) w.1) (β b) w.2 -
        pathCutoffCode ε (wordPath (N n) (r n) (rotatedWord (m n) w.1)) (β b) w.2|}
    have hpre : {w | l < |C n w (b, i) - G ε (F n w) (b, i)|} = T ⁻¹' S := by
      ext w
      simp [T, S, C, F, G]
    calc
      ((arrangedLaw (ν n)).prod (wordCodesLimitTimeLaw q))
          {w | l < |C n w (b, i) - G ε (F n w) (b, i)|}
          = ((arrangedLaw (ν n)).prod (wordCodesLimitTimeLaw q))
              (T ⁻¹' S) := by rw [hpre]
      _ ≤ (((arrangedLaw (ν n)).prod (wordCodesLimitTimeLaw q)).map T) S :=
        Measure.le_map_apply hT.measurable.aemeasurable S
      _ = ((arrangedLaw (ν n)).prod (volume : Measure (I × I))) S := by rw [hT.map_eq]
      _ ≤ ENNReal.ofReal η := hn
  have hcut := tendstoInDistribution_of_cutoff
    (E := D 1 ℝ × (Fin q → I × I))
    (J := Fin 2 × Fin q)
    (Ω := fun j => ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I))
    (μ := fun j => (arrangedLaw (ν j)).prod (wordCodesLimitTimeLaw q))
    (Q := Q.prod (wordCodesLimitTimeLaw q))
    (F := F) (C := C) (G := G) (G₀ := G₀) (S := Sjump)
    hS_countable hF hC hGm hGc hG hclose
  let assemble : ((D 1 ℝ × (Fin q → I × I)) × (Fin 2 × Fin q → ℝ)) →
      D 1 ℝ × (Fin q → I × I) × (Fin 2 → Fin q → ℝ) := fun x =>
    (x.1.1, x.1.2, fun b i => x.2 (b, i))
  have hassemble : Continuous assemble := by
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_pi fun b => continuous_pi fun i =>
        (continuous_apply (b, i)).comp continuous_snd
  have hfin := hcut.continuous_comp hassemble
  simpa [assemble, F, C, G, G₀, Function.comp_def] using hfin


private theorem tendstoInDistribution_wordCode_of_pos (hr : Tendsto r atTop atTop)
    (hrpos : ∀ j, 0 < r j)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hdeg : ∀ j, ∀ᵐ x ∂ν j, ∀ i, x i ≤ 1 ∨ d j ≤ x i)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q) (q : ℕ) :
    TendstoInDistribution
      (fun j (w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I)) =>
        (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2,
          fun (b : Fin 2) (i : Fin q) => wordCode (N j) (r j) (rotatedWord (m j) w.1) b (w.2 i))) atTop
      (fun w : D 1 ℝ × (Fin q → I × I) => (w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode w.1 b (w.2 i)))
      (fun j => (arrangedLaw (ν j)).prod (Measure.pi fun _ => volume)) (Q.prod (Measure.pi fun _ => volume)) := by
  have h := tendstoInDistribution_wordCode_of_pos_gen (N := N) (r := r) (ν := ν)
    hr hrpos hsum hbdd id (fun _ => ⟨d, hd, hdeg⟩) m hjump hpath q
  simpa using h
/-- In the setting of `exists_eventually_measure_wordCode_sub_le`, if the rescaled paths of the rotated words
converge in law to a path without negative jumps, then they converge jointly with independent uniform times
and with the codes at these times, to the path, the times, and the codes of the path with coefficients `1/2`
and `1/3` on its continuous part. -/
theorem tendstoInDistribution_wordCode (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hdeg : ∀ j, ∀ᵐ x ∂ν j, ∀ i, x i ≤ 1 ∨ d j ≤ x i)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q) (q : ℕ) :
    TendstoInDistribution
      (fun j (w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I)) =>
        (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2,
          fun (b : Fin 2) (i : Fin q) => wordCode (N j) (r j) (rotatedWord (m j) w.1) b (w.2 i))) atTop
      (fun w : D 1 ℝ × (Fin q → I × I) => (w.1, w.2, fun (b : Fin 2) (i : Fin q) => pathCode w.1 b (w.2 i)))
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
  have hpath' : TendstoInDistribution (fun j ω => wordPath (N j) (r' j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q := by
    refine ⟨fun j => (measurable_of_countable _).aemeasurable, hpath.aemeasurable_limit, ?_⟩
    refine hpath.tendsto.congr' ?_
    filter_upwards [heqr] with j hj
    apply Subtype.ext
    simp [hj]
  have hmain := tendstoInDistribution_wordCode_of_pos (N := N) (ν := ν) hr'tend hr'pos
    hsum hbdd' hd hdeg m hjump hpath' q
  refine ⟨?_, hmain.aemeasurable_limit, ?_⟩
  · intro j
    exact (measurable_final_wordCode N r m q j).aemeasurable
  · refine hmain.tendsto.congr' ?_
    filter_upwards [heqr] with j hj
    apply Subtype.ext
    simp [hj]


/-- The convergence of the variance codes in `tendstoInDistribution_wordCode` needs no condition on the degrees. -/
theorem tendstoInDistribution_wordCode_one (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hjump : ∀ᵐ f ∂Q, NoNegJump f)
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q) (q : ℕ) :
    TendstoInDistribution
      (fun j (w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (Fin q → I × I)) =>
        (wordPath (N j) (r j) (rotatedWord (m j) w.1), w.2,
          fun i : Fin q => wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 (w.2 i))) atTop
      (fun w : D 1 ℝ × (Fin q → I × I) => (w.1, w.2, fun i : Fin q => pathCode w.1 1 (w.2 i)))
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
  have hpath' : TendstoInDistribution (fun j ω => wordPath (N j) (r' j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q := by
    refine ⟨fun j => (measurable_of_countable _).aemeasurable, hpath.aemeasurable_limit, ?_⟩
    refine hpath.tendsto.congr' ?_
    filter_upwards [heqr] with j hj
    apply Subtype.ext
    simp [hj]
  have hmain := tendstoInDistribution_wordCode_of_pos_gen (N := N) (ν := ν) hr'tend hr'pos
    hsum hbdd' (β := fun _ => 1)
    (hdeg := fun h => by
      rcases h with ⟨b, hb⟩
      exact absurd hb (by decide))
    m hjump hpath' q
  let proj : D 1 ℝ × (Fin q → I × I) × (Fin 2 → Fin q → ℝ) →
      D 1 ℝ × (Fin q → I × I) × (Fin q → ℝ) := fun x =>
    (x.1, x.2.1, fun i => x.2.2 1 i)
  have hproj_cont : Continuous proj := by
    refine Continuous.prodMk continuous_fst ?_
    refine Continuous.prodMk (continuous_fst.comp continuous_snd) ?_
    exact continuous_pi fun i =>
      (continuous_apply i).comp ((continuous_apply (1 : Fin 2)).comp
        (continuous_snd.comp continuous_snd))
  have hproj := hmain.continuous_comp hproj_cont
  refine ⟨?_, hproj.aemeasurable_limit, ?_⟩
  · intro j
    exact (hproj_cont.measurable.comp (measurable_final_wordCode N r m q j)).aemeasurable
  · refine hproj.tendsto.congr' ?_
    filter_upwards [heqr] with j hj
    apply Subtype.ext
    simp [Function.comp_def, proj, hj]

end LevyMaps
