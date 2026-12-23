module

public import LevyMaps.Proofs.Levy.MeshExchange
public import LevyMaps.Proofs.Levy.MeshIncrements
public import LevyMaps.Proofs.Levy.PermutationComparison
public import LevyMaps.Proofs.Levy.NoNegJump
public import LevyMaps.Proofs.Levy.ExcursionConvergence
public import LevyMaps.Proofs.Theorem12.SkipFreeRow
public import LevyMaps.Proofs.Theorem12.WordPath
public import LevyMaps.Proofs.Theorem12.TwoPointCosts
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Approximation of a bridge by uniformly arranged words of degrees
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval BoundedContinuousFunction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple}
  {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}


/-! ### Elementary finite sums

-/

private lemma fin_sum_filter_lt_eq_sum_range_dite {n k : ℕ} (hk : k ≤ n) (F : Fin n → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), F i) =
      ∑ j ∈ Finset.range k, if hj : j < n then F ⟨j, hj⟩ else 0 := by
  classical
  rw [Finset.sum_filter]
  rw [Finset.sum_fin_eq_sum_range (fun i : Fin n => if (i : ℕ) < k then F i else 0)]
  let f : ℕ → ℝ := fun j => if hj : j < n then (if j < k then F ⟨j, hj⟩ else 0) else 0
  have hL : (∑ j ∈ Finset.range n,
      (if hj : j < n then (if j < k then F ⟨j, hj⟩ else 0) else 0)) =
      ∑ j ∈ Finset.range n, f j := rfl
  rw [hL]
  have hR : (∑ j ∈ Finset.range k, if hj : j < n then F ⟨j, hj⟩ else 0) =
      ∑ j ∈ Finset.range k, f j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hjn : j < n := lt_of_lt_of_le hjk hk
    simp [f, hjk, hjn]
  rw [hR]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.mpr hk) ?_
  intro j hjrange hjnot
  have hjk : ¬ j < k := by
    intro h
    exact hjnot (Finset.mem_range.mpr h)
  have hjn : j < n := Finset.mem_range.mp hjrange
  simp [f, hjk, hjn]

private lemma wordPath_arrangedWord_eq_permutedPath {n : ℕ} (r : ℝ) (x : Fin n → ℕ)
    (p : Equiv.Perm (Fin n)) :
    wordPath n r (arrangedWord x p) =
      permutedPath (fun i : Fin n => ((x i : ℝ) - 1) / r) p := by
  classical
  apply BGW.Skorokhod.ext
  intro t
  let k : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hk : k ≤ n := BGW.Skorokhod.ExchangeableBlockBridge.floor_le_grid n t
  let F : Fin n → ℝ := fun i => (x i : ℝ) - 1
  have hword : wordWalk (arrangedWord x p) k =
      ∑ j ∈ Finset.range k,
        if hj : j < n then ((x (p ⟨j, hj⟩) : ℤ) - 1) else 0 := by
    unfold wordWalk
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hjn : j < n := lt_of_lt_of_le hjk hk
    simp [arrangedWord, hjn]
  have hwordR : (wordWalk (arrangedWord x p) k : ℝ) =
      ∑ j ∈ Finset.range k, if hj : j < n then F (p ⟨j, hj⟩) else 0 := by
    rw [hword, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjn : j < n
    · simp [hjn, F]
    · simp [hjn]
  have hsum := fin_sum_filter_lt_eq_sum_range_dite hk (fun i : Fin n => F (p i))
  have hperm : permutedPath (fun i : Fin n => F i / r) p t =
      (∑ j ∈ Finset.range k, if hj : j < n then F (p ⟨j, hj⟩) else 0) / r := by
    calc permutedPath (fun i : Fin n => F i / r) p t
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), F (p i) / r := by
          simp [permutedPath, k]
      _ = (∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), F (p i)) / r := by
          rw [Finset.sum_div]
      _ = (∑ j ∈ Finset.range k, if hj : j < n then F (p ⟨j, hj⟩) else 0) / r := by
          rw [hsum]
  change wordPath n r (arrangedWord x p) t = permutedPath (fun i : Fin n => F i / r) p t
  rw [show wordPath n r (arrangedWord x p) t =
      (wordWalk (arrangedWord x p) k : ℝ) / r from rfl, hperm, hwordR]

private lemma sum_meshIncrement_filter_eq {m : ℕ} (f : D 1 ℝ) {k : ℕ} (hk : k ≤ m) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), meshIncrement m f i) =
      f (Set.projIcc 0 1 zero_le_one ((k : ℝ) / m)) - f 0 := by
  classical
  let g : ℕ → ℝ := fun j => f (Set.projIcc 0 1 zero_le_one ((j : ℝ) / m))
  have hterm : ∀ i : Fin m, meshIncrement m f i = g (i.val + 1) - g i.val := by
    intro i
    have h1 : (((i.val + 1 : ℕ) : ℝ)) = (i : ℝ) + 1 := by
      push_cast
      ring
    unfold meshIncrement
    simp [g, h1]
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), meshIncrement m f i) =
      ∑ j ∈ Finset.range k, (g (j + 1) - g j) := by
    rw [Finset.sum_filter]
    have hL : (∑ i : Fin m, if (i : ℕ) < k then meshIncrement m f i else 0) =
        ∑ i : Fin m, if (i : ℕ) < k then (g (i.val + 1) - g i.val) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs
      · exact hterm i
      · rfl
    rw [hL, Fin.sum_univ_eq_sum_range
      (fun j : ℕ => if j < k then (g (j + 1) - g j) else 0) m]
    have hsub : Finset.range k ⊆ Finset.range m := Finset.range_mono hk
    have hrestrict : (∑ j ∈ Finset.range m, if j < k then (g (j + 1) - g j) else 0) =
        ∑ j ∈ Finset.range k, if j < k then (g (j + 1) - g j) else 0 := by
      symm
      refine Finset.sum_subset hsub ?_
      intro j _ hj
      have hjk : ¬ j < k := by simpa using hj
      simp [hjk]
    rw [hrestrict]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    simp [hjk]
  rw [hsum, Finset.sum_range_sub g k]
  have h0 : g 0 = f 0 := by
    simp [g, Set.projIcc_left]
  rw [h0]

private lemma sum_meshIncrement_eq_sub {m : ℕ} (hm : 0 < m) (f : D 1 ℝ) :
    ∑ i : Fin m, meshIncrement m f i = f 1 - f 0 := by
  have h := sum_meshIncrement_filter_eq f (k := m) le_rfl
  have hfilt : (Finset.univ.filter (fun i : Fin m => (i : ℕ) < m)) = Finset.univ := by
    ext i
    simp
  rw [hfilt] at h
  have h1 : (((m : ℕ) : ℝ) / m) = 1 := by
    have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hm
    field_simp
  rw [h1] at h
  have hproj : Set.projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := by
    simp [Set.projIcc_right]
  rw [hproj] at h
  simpa using h

private lemma exists_unitInterval_floor_mul_eq {m k : ℕ} (hk : k ≤ m) :
    ∃ t : I, ⌊(m : ℝ) * (t : ℝ)⌋₊ = k := by
  by_cases hm : m = 0
  · subst m
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact ⟨0, by simp⟩
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  refine ⟨⟨(k : ℝ) / m, ?_, ?_⟩, ?_⟩
  · positivity
  · rw [div_le_one hmpos]
    exact_mod_cast hk
  · have hval : (m : ℝ) * ((k : ℝ) / (m : ℝ)) = (k : ℝ) := by
      field_simp
    change ⌊(m : ℝ) * ((k : ℝ) / (m : ℝ))⌋₊ = k
    rw [hval, Nat.floor_natCast]

private lemma permutedPath_eq_permutedPath_comp {m : ℕ} (x : Fin m → ℝ)
    (p : Equiv.Perm (Fin m)) :
    permutedPath x p = permutedPath (x ∘ p) 1 := by
  apply BGW.Skorokhod.ext
  intro t
  simp [permutedPath]

private lemma permutedPath_meshIncrement_one_eq_of_zero {m : ℕ} {f : D 1 ℝ}
    (hf0 : f 0 = 0) (t : I) :
    permutedPath (meshIncrement m f) 1 t =
      f (Set.projIcc 0 1 zero_le_one
        (((⌊(m : ℝ) * (t : ℝ)⌋₊ : ℕ) : ℝ) / m)) := by
  let k : ℕ := ⌊(m : ℝ) * (t : ℝ)⌋₊
  have hk : k ≤ m := BGW.Skorokhod.ExchangeableBlockBridge.floor_le_grid m t
  calc permutedPath (meshIncrement m f) 1 t
      = ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k), meshIncrement m f i := by
        simp [permutedPath, k]
    _ = f (Set.projIcc 0 1 zero_le_one ((k : ℝ) / m)) - f 0 :=
        sum_meshIncrement_filter_eq f hk
    _ = f (Set.projIcc 0 1 zero_le_one ((k : ℝ) / m)) := by rw [hf0, sub_zero]

private lemma exists_abs_eval_of_permutedPath_meshIncrement_one {m : ℕ}
    {f : D 1 ℝ} (hf0 : f 0 = 0) {r : ℝ}
    (h : ∃ t : I, r ≤ |permutedPath (meshIncrement m f) 1 t|) :
    ∃ t : I, r ≤ |f t| := by
  obtain ⟨t, ht⟩ := h
  let k : ℕ := ⌊(m : ℝ) * (t : ℝ)⌋₊
  have hk : k ≤ m := BGW.Skorokhod.ExchangeableBlockBridge.floor_le_grid m t
  refine ⟨Set.projIcc 0 1 zero_le_one ((k : ℝ) / m), ?_⟩
  have hval := permutedPath_meshIncrement_one_eq_of_zero (m := m) hf0 t
  rw [hval] at ht
  exact ht

private lemma measurable_permutedPath_fixed {m : ℕ} (p : Equiv.Perm (Fin m)) :
    Measurable (fun x : Fin m → ℝ => permutedPath x p) := by
  rw [measurable_iff_comap_le]
  change MeasurableSpace.comap (fun x : Fin m → ℝ => permutedPath x p)
      (inferInstance : MeasurableSpace (D 1 ℝ)) ≤
    (inferInstance : MeasurableSpace (Fin m → ℝ))
  rw [measurableSpace_eq_iSup_comap_eval (T := 1) (E := ℝ) (S := Set.univ)
    dense_univ zero_le_one (Set.mem_univ _)]
  simp only [MeasurableSpace.comap_iSup, iSup_le_iff, MeasurableSpace.comap_comp,
    Function.comp_def, Set.mem_univ, iSup_true]
  intro t
  have hsum : Measurable (fun x : Fin m → ℝ =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < ⌊(m : ℝ) * (t : ℝ)⌋₊),
        x (p i)) :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply (p i))
  exact hsum.comap_le

private lemma measurable_comp_equivPerm {m : ℕ} (p : Equiv.Perm (Fin m)) :
    Measurable (fun x : Fin m → ℝ => x ∘ p) := by
  apply Measurable.of_eval
  intro i
  exact measurable_pi_apply (p i)

private lemma measurable_scaleNatRow {n : ℕ} (r : ℝ) :
    Measurable (fun x : Fin n → ℕ => fun i : Fin n => ((x i : ℝ) - 1) / r) := by
  apply Measurable.of_eval
  intro i
  exact measurable_of_countable (fun x : Fin n → ℕ => ((x i : ℝ) - 1) / r)

private lemma measurable_permutedPath_apply_fst {m : ℕ} (ξ : D 1 ℝ → Fin m → ℝ)
    (hξ : Measurable ξ) (p : Equiv.Perm (Fin m)) (F : D 1 ℝ →ᵇ ℝ) :
    Measurable (fun f : D 1 ℝ => F (permutedPath (ξ f) p)) :=
  F.continuous.measurable.comp ((measurable_permutedPath_fixed p).comp hξ)

private lemma measurable_of_discrete_snd {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [Countable β] [DiscreteMeasurableSpace β]
    {g : α × β → γ} (hg : ∀ b, Measurable (fun a => g (a, b))) : Measurable g := by
  intro s hs
  have hpre : g ⁻¹' s = ⋃ b : β, ((fun a => g (a, b)) ⁻¹' s) ×ˢ ({b} : Set β) := by
    ext x
    obtain ⟨a, b⟩ := x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨b, h, rfl⟩
    · rintro ⟨b', h, hb⟩
      subst hb
      exact h
  rw [hpre]
  exact MeasurableSet.iUnion fun b => (hg b hs).prod MeasurableSet.of_discrete

private lemma integral_bcf_le_norm {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (F : D 1 ℝ →ᵇ ℝ) (G : α → D 1 ℝ) :
    |∫ a, F (G a) ∂μ| ≤ ‖F‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := μ) (f := fun a => F (G a))
    (C := ‖F‖) (Filter.Eventually.of_forall fun a => F.norm_coe_le_norm (G a))
  simpa using h


private lemma integral_wordPath_arrangedWord_eq
    (Q : Measure (D 1 ℝ)) [IsProbabilityMeasure Q] (m : ℕ) (F : D 1 ℝ →ᵇ ℝ) :
    ∫ z : (Fin (m ^ 5) → ℕ) × Equiv.Perm (Fin (m ^ 5)),
        F (wordPath (m ^ 5) ((m : ℝ) ^ 3) (arrangedWord z.1 z.2))
        ∂((Q.map (fun f : D 1 ℝ => skipFreeRow (m ^ 5) (meshIncrement m f))).prod
          (uniformOn (univ : Set (Equiv.Perm (Fin (m ^ 5))))))
      = ∫ f : D 1 ℝ, ∫ p : Equiv.Perm (Fin (m ^ 5)),
          F (permutedPath (fun i : Fin (m ^ 5) =>
            ((skipFreeRow (m ^ 5) (meshIncrement m f) i : ℝ) - 1) / (m : ℝ) ^ 3) p)
          ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m ^ 5))))) ∂Q := by
  classical
  let ν : Measure (Fin (m ^ 5) → ℕ) :=
    Q.map (fun f : D 1 ℝ => skipFreeRow (m ^ 5) (meshIncrement m f))
  let U : Measure (Equiv.Perm (Fin (m ^ 5))) :=
    uniformOn (univ : Set (Equiv.Perm (Fin (m ^ 5))))
  let φ : D 1 ℝ → (Fin (m ^ 5) → ℕ) :=
    fun f => skipFreeRow (m ^ 5) (meshIncrement m f)
  let H : (Fin (m ^ 5) → ℕ) → Equiv.Perm (Fin (m ^ 5)) → ℝ :=
    fun x p => F (wordPath (m ^ 5) ((m : ℝ) ^ 3) (arrangedWord x p))
  have hHmeas : AEStronglyMeasurable (Function.uncurry H) (ν.prod U) :=
    Measurable.of_discrete.aestronglyMeasurable
  have hHint : Integrable (Function.uncurry H) (ν.prod U) :=
    Integrable.of_bound hHmeas ‖F‖
      (Filter.Eventually.of_forall fun z => F.norm_coe_le_norm _)
  have hfub := integral_prod (Function.uncurry H) hHint
  have hφmeas : Measurable φ :=
    (measurable_skipFreeRow m (m ^ 5)).comp (measurable_meshIncrement m)
  let G : (Fin (m ^ 5) → ℕ) → ℝ := fun x =>
    ∫ p : Equiv.Perm (Fin (m ^ 5)),
      F (permutedPath (fun i : Fin (m ^ 5) => ((x i : ℝ) - 1) / (m : ℝ) ^ 3) p) ∂U
  have hGmeas : Measurable G := Measurable.of_discrete
  have hword : ∀ x p,
      H x p = F (permutedPath (fun i : Fin (m ^ 5) => ((x i : ℝ) - 1) / (m : ℝ) ^ 3) p) := by
    intro x p
    simp only [H]
    rw [wordPath_arrangedWord_eq_permutedPath]
  have hinner : ∀ x, ∫ p, H x p ∂U = G x := by
    intro x
    apply integral_congr_ae
    filter_upwards with p
    exact hword x p
  have hmap := (integral_map (μ := Q) (φ := φ)
    (f := G) hφmeas.aemeasurable hGmeas.aestronglyMeasurable).symm
  have hmain : ∫ z : (Fin (m ^ 5) → ℕ) × Equiv.Perm (Fin (m ^ 5)),
      Function.uncurry H z ∂(ν.prod U) =
      ∫ f : D 1 ℝ, ∫ p : Equiv.Perm (Fin (m ^ 5)),
        F (permutedPath (fun i : Fin (m ^ 5) =>
          ((skipFreeRow (m ^ 5) (meshIncrement m f) i : ℝ) - 1) / (m : ℝ) ^ 3) p)
        ∂U ∂Q := by
    calc ∫ z, Function.uncurry H z ∂(ν.prod U)
        = ∫ x, ∫ p, H x p ∂U ∂ν := by
          simpa only [Function.uncurry] using hfub
      _ = ∫ x, G x ∂ν := by
          apply integral_congr_ae
          filter_upwards with x
          exact hinner x
      _ = ∫ f, G (φ f) ∂Q := by
          simpa only [ν, φ] using hmap.symm
      _ = ∫ f : D 1 ℝ, ∫ p : Equiv.Perm (Fin (m ^ 5)),
            F (permutedPath (fun i : Fin (m ^ 5) =>
              ((skipFreeRow (m ^ 5) (meshIncrement m f) i : ℝ) - 1) / (m : ℝ) ^ 3) p)
            ∂U ∂Q := rfl
  simpa only [ν, U, H, Function.uncurry] using hmain

private lemma integral_permutedPath_meshIncrement_eq (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) (m : ℕ) (F : D 1 ℝ →ᵇ ℝ) (p : Equiv.Perm (Fin m)) :
    ∫ f, F (permutedPath (meshIncrement m f) p) ∂Q =
      ∫ f, F (permutedPath (meshIncrement m f) 1) ∂Q := by
  let φp : D 1 ℝ → Fin m → ℝ := fun f => meshIncrement m f ∘ p
  let φ1 : D 1 ℝ → Fin m → ℝ := fun f => meshIncrement m f
  have hφp_meas : Measurable φp :=
    (measurable_comp_equivPerm p).comp (measurable_meshIncrement m)
  have hφ1_meas : Measurable φ1 := measurable_meshIncrement m
  have hmap : Q.map φp = Q.map φ1 := by
    simpa [φp, φ1] using hQ.map_meshIncrement_comp_perm hT hX hint m p
  have hJmeas : AEStronglyMeasurable (fun x : Fin m → ℝ =>
      F (permutedPath x 1)) (Q.map φp) :=
    (F.continuous.measurable.comp (measurable_permutedPath_fixed 1)).aestronglyMeasurable
  have hJmeas' : AEStronglyMeasurable (fun x : Fin m → ℝ =>
      F (permutedPath x 1)) (Q.map φ1) := by
    rw [← hmap]
    exact hJmeas
  calc ∫ f, F (permutedPath (meshIncrement m f) p) ∂Q
      = ∫ f, F (permutedPath (φp f) 1) ∂Q := by
        apply integral_congr_ae
        filter_upwards with f
        exact congrArg F (by
          simpa only [φp] using permutedPath_eq_permutedPath_comp (meshIncrement m f) p)
    _ = ∫ x, F (permutedPath x 1) ∂(Q.map φp) :=
        (integral_map hφp_meas.aemeasurable hJmeas).symm
    _ = ∫ x, F (permutedPath x 1) ∂(Q.map φ1) := by rw [hmap]
    _ = ∫ f, F (permutedPath (meshIncrement m f) 1) ∂Q := by
        simpa [φ1] using integral_map hφ1_meas.aemeasurable hJmeas'

private lemma integral_permutedPath_uniform_eq (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) (m : ℕ) (F : D 1 ℝ →ᵇ ℝ) :
    ∫ f, ∫ p : Equiv.Perm (Fin m),
        F (permutedPath (meshIncrement m f) p)
        ∂(uniformOn (univ : Set (Equiv.Perm (Fin m)))) ∂Q =
      ∫ f, F (permutedPath (meshIncrement m f) 1) ∂Q := by
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let U : Measure (Equiv.Perm (Fin m)) :=
    uniformOn (univ : Set (Equiv.Perm (Fin m)))
  let G : D 1 ℝ → Equiv.Perm (Fin m) → ℝ :=
    fun f p => F (permutedPath (meshIncrement m f) p)
  have hU : IsProbabilityMeasure U := by
    dsimp only [U]
    infer_instance
  have hGmeas : Measurable (Function.uncurry G) := by
    apply measurable_of_discrete_snd
    intro p
    exact measurable_permutedPath_apply_fst (meshIncrement m)
      (measurable_meshIncrement m) p F
  have hGint : Integrable (Function.uncurry G) (Q.prod U) :=
    Integrable.of_bound hGmeas.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun z => F.norm_coe_le_norm _)
  have hswap : ∫ f, ∫ p, G f p ∂U ∂Q = ∫ p, ∫ f, G f p ∂Q ∂U :=
    integral_integral_swap (μ := Q) (ν := U) hGint
  calc ∫ f, ∫ p : Equiv.Perm (Fin m),
        F (permutedPath (meshIncrement m f) p)
        ∂(uniformOn (univ : Set (Equiv.Perm (Fin m)))) ∂Q
      = ∫ f, ∫ p, G f p ∂U ∂Q := rfl
    _ = ∫ p, ∫ f, G f p ∂Q ∂U := hswap
    _ = ∫ p, ∫ f, G f 1 ∂Q ∂U := by
        apply integral_congr_ae
        filter_upwards with p
        exact integral_permutedPath_meshIncrement_eq hT hX hint hQ m F p
    _ = ∫ f, G f 1 ∂Q := by
        simp [U]

private lemma tendsto_permutedPath_meshIncrement_integral (hX : IsLevyProcess T X P)
    (hQ : IsBridgeLaw X P Q) (F : D 1 ℝ →ᵇ ℝ) :
    Tendsto (fun m : ℕ => ∫ f, F (permutedPath (meshIncrement m f) 1) ∂Q)
      atTop (𝓝 (∫ f, F f ∂Q)) := by
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hae := IsBridgeLaw.ae_zero hX hQ
  have hmeas : ∀ m : ℕ, AEStronglyMeasurable
      (fun f : D 1 ℝ => F (permutedPath (meshIncrement m f) 1)) Q := by
    intro m
    exact (measurable_permutedPath_apply_fst (meshIncrement m)
      (measurable_meshIncrement m) 1 F).aestronglyMeasurable
  have hbound : ∀ m : ℕ, ∀ᵐ f ∂Q,
      ‖F (permutedPath (meshIncrement m f) 1)‖ ≤ ‖F‖ :=
    fun _ => Filter.Eventually.of_forall fun f => F.norm_coe_le_norm _
  have hlim : ∀ᵐ f ∂Q, Tendsto (fun m : ℕ =>
      F (permutedPath (meshIncrement m f) 1)) atTop (𝓝 (F f)) := by
    filter_upwards [hae] with f hf0
    exact F.continuous.tendsto f |>.comp (tendsto_permutedPath_meshIncrement hf0)
  exact tendsto_integral_of_dominated_convergence (bound := fun _ : D 1 ℝ => ‖F‖)
    (F := fun m f => F (permutedPath (meshIncrement m f) 1))
    (f := fun f => F f) hmeas (integrable_const ‖F‖) hbound hlim


private lemma measurableSet_exists_abs_permutedPath {α : Type*} [MeasurableSpace α] {m : ℕ}
    {x : α → Fin m → ℝ} (hx : Measurable x) (p : Equiv.Perm (Fin m)) (r : ℝ) :
    MeasurableSet {a : α | ∃ t : I, r ≤ |permutedPath (x a) p t|} := by
  classical
  have hset : {a : α | ∃ t : I, r ≤ |permutedPath (x a) p t|} =
      ⋃ k : Fin (m + 1), {a : α | r ≤ |∑ i ∈ Finset.univ.filter
        (fun i : Fin m => (i : ℕ) < (k : ℕ)), x a (p i)|} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨t, ht⟩
      let k0 : ℕ := ⌊(m : ℝ) * (t : ℝ)⌋₊
      have hk0 : k0 ≤ m := BGW.Skorokhod.ExchangeableBlockBridge.floor_le_grid m t
      refine ⟨⟨k0, Nat.lt_succ_of_le hk0⟩, ?_⟩
      simpa [permutedPath, k0] using ht
    · rintro ⟨k, hk⟩
      have hkm : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
      obtain ⟨t, ht⟩ := exists_unitInterval_floor_mul_eq hkm
      refine ⟨t, ?_⟩
      have hpk : permutedPath (x a) p t =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < (k : ℕ)), x a (p i) := by
        change (∑ i ∈ Finset.univ.filter (fun i : Fin m =>
          (i : ℕ) < ⌊(m : ℝ) * (t : ℝ)⌋₊), x a (p i)) = _
        rw [ht]
      rw [hpk]
      exact hk
  rw [hset]
  apply MeasurableSet.iUnion
  intro k
  have hsum : Measurable (fun a : α =>
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < (k : ℕ)), x a (p i)) := by
    refine Finset.measurable_sum _ ?_
    intro i _
    exact (measurable_pi_apply (p i)).comp hx
  exact measurableSet_Ici.preimage (continuous_abs.measurable.comp hsum)

private lemma tendsto_measureReal_exists_abs_eval (μ : Measure (D 1 ℝ)) [IsProbabilityMeasure μ] :
    Tendsto (fun n : ℕ => μ.real {f : D 1 ℝ | ∃ t : I, (n : ℝ) < |f t|}) atTop (𝓝 0) := by
  classical
  let s : ℕ → Set (D 1 ℝ) := fun n => {f : D 1 ℝ | ∃ t : I, (n : ℝ) < |f t|}
  have hsopen : ∀ n, IsOpen (s n) := by
    intro n
    have h := BGW.Skorokhod.isOpen_setOf_exists_eval_mem (T := 1) (E := ℝ)
      (U := {x : ℝ | (n : ℝ) < |x|})
      (isOpen_lt continuous_const continuous_abs) (-1) 2
    convert h using 1
    ext f
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, by linarith [t.2.1], by linarith [t.2.2], ht⟩
    · rintro ⟨t, _, _, ht⟩
      exact ⟨t, ht⟩
  have hanti : Antitone s := by
    intro n m hnm f hf
    obtain ⟨t, ht⟩ := hf
    exact ⟨t, lt_of_le_of_lt (Nat.cast_le.mpr hnm) ht⟩
  have hinter : (⋂ n, s n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range (f : D 1 ℝ))
    let N : ℕ := Nat.ceil (C + |f 0|)
    have hfN : f ∈ s N := by
      exact Set.mem_iInter.mp hf N
    obtain ⟨t, ht⟩ := hfN
    have hbound : |f t| ≤ C + |f 0| := by
      have hd : dist (f t) (f 0) ≤ C := hC t 0
      rw [Real.dist_eq] at hd
      have htri : |f t| ≤ |f t - f 0| + |f 0| := by
        simpa [sub_add_cancel] using abs_add_le (f t - f 0) (f 0)
      linarith
    have hle : C + |f 0| ≤ (N : ℝ) := Nat.le_ceil _
    linarith
  have hENN : Tendsto (fun n => μ (s n)) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (μ := μ)
      (s := s) (fun n => (hsopen n).measurableSet.nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    simpa [Function.comp_def, hinter] using hlim
  have hreal : Tendsto (fun n => (μ (s n)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hENN
  simpa [s, Measure.real] using hreal

private lemma exists_measure_exists_abs_eval_le (μ : Measure (D 1 ℝ)) [IsProbabilityMeasure μ]
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ μ.real {f : D 1 ℝ | ∃ t : I, √(K / 8) ≤ |f t|} ≤ η := by
  have hlim := Metric.tendsto_atTop.mp (tendsto_measureReal_exists_abs_eval μ) η hη
  obtain ⟨N, hN⟩ := hlim
  let K : ℝ := 8 * ((N : ℝ) + 1) ^ 2
  refine ⟨K, ?_, ?_⟩
  · have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    dsimp [K]
    nlinarith
  · have hNle := hN N le_rfl
    have hNabs : |μ.real {f : D 1 ℝ | ∃ t : I, (N : ℝ) < |f t|}| < η := by
      simpa [Real.dist_eq] using hNle
    have hNlt : μ.real {f : D 1 ℝ | ∃ t : I, (N : ℝ) < |f t|} < η := by
      rwa [abs_of_nonneg measureReal_nonneg] at hNabs
    have hsqrt : Real.sqrt (K / 8) = (N : ℝ) + 1 := by
      dsimp [K]
      have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
      have hdiv : 8 * ((N : ℝ) + 1) ^ 2 / 8 = ((N : ℝ) + 1) ^ 2 := by
        field_simp
      rw [hdiv, Real.sqrt_sq hN1]
    have hsubset : {f : D 1 ℝ | ∃ t : I, √(K / 8) ≤ |f t|} ⊆
        {f : D 1 ℝ | ∃ t : I, (N : ℝ) < |f t|} := by
      intro f hf
      obtain ⟨t, ht⟩ := hf
      rw [hsqrt] at ht
      exact ⟨t, by linarith⟩
    exact le_trans (measureReal_mono hsubset) hNlt.le

private lemma tendsto_measureReal_negIncrement_bad (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun m : ℕ =>
      Q.real {f : D 1 ℝ | ∃ i : Fin m, meshIncrement m f i < -δ}) atTop (𝓝 0) := by
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  classical
  let bad : ℕ → D 1 ℝ → ℝ := fun m f =>
    if ∃ i : Fin m, meshIncrement m f i < -δ then (1 : ℝ) else 0
  have hset_meas : ∀ m, MeasurableSet {f : D 1 ℝ | ∃ i : Fin m, meshIncrement m f i < -δ} := by
    intro m
    have hset : {f : D 1 ℝ | ∃ i : Fin m, meshIncrement m f i < -δ} =
        ⋃ i : Fin m, {f : D 1 ℝ | meshIncrement m f i < -δ} := by
      ext f
      simp
    rw [hset]
    apply MeasurableSet.iUnion
    intro i
    have hmeas : Measurable (fun f : D 1 ℝ => meshIncrement m f i) :=
      (measurable_pi_apply i).comp (measurable_meshIncrement m)
    exact measurableSet_lt hmeas measurable_const
  have hbad_meas : ∀ m, Measurable (bad m) := by
    intro m
    exact Measurable.ite (hset_meas m) measurable_const measurable_const
  have hbad_lim : ∀ᵐ f ∂Q, Tendsto (fun m : ℕ => bad m f) atTop (𝓝 0) := by
    filter_upwards [IsBridgeLawTo.ae_noNegJump hT hX hint hQ.isBridgeLawTo] with f hf
    have hev := NoNegJump.eventually_neg_le_meshIncrement (f := f) hf hδ
    have hev0 : ∀ᶠ m : ℕ in atTop, bad m f = 0 := by
      filter_upwards [hev] with m hm
      have hno : ¬ ∃ i : Fin m, meshIncrement m f i < -δ := by
        rintro ⟨i, hi⟩
        have := hm i
        linarith
      simp [bad, hno]
    exact tendsto_const_nhds.congr' (hev0.mono fun m hm => hm.symm)
  have hbound : ∀ m, ∀ᵐ f ∂Q, ‖bad m f‖ ≤ (1 : ℝ) := by
    intro m
    filter_upwards with f
    unfold bad
    split_ifs <;> simp
  have hT1 := tendsto_integral_of_dominated_convergence
    (bound := fun _ : D 1 ℝ => (1 : ℝ))
    (F := bad) (f := fun _ => (0 : ℝ))
    (fun m => (hbad_meas m).aestronglyMeasurable) (integrable_const 1) hbound hbad_lim
  have hsimp : (fun m => ∫ f, bad m f ∂Q) =
      fun m => Q.real {f : D 1 ℝ | ∃ i : Fin m, meshIncrement m f i < -δ} := by
    funext m
    have hbad_eq : bad m =
        {f : D 1 ℝ | ∃ i : Fin m, meshIncrement m f i < -δ}.indicator (1 : D 1 ℝ → ℝ) := by
      funext f
      unfold bad
      by_cases h : ∃ i : Fin m, meshIncrement m f i < -δ <;> simp [h]
    rw [hbad_eq, integral_indicator_one (hset_meas m)]
  rw [hsimp] at hT1
  simpa using hT1

private lemma energy_measureReal_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) {m : ℕ} (hm : 0 < m)
    (K : ℝ) {c : ℝ} (hc : 0 < c)
    (henergy : ∀ {m : ℕ} (x : Fin m → ℝ),
      ENNReal.ofReal c ≤ uniformOn (univ : Set (Equiv.Perm (Fin m)))
        {p | ∃ t : I, √((∑ i, x i ^ 2) / 8) ≤ |permutedPath x p t - (∑ i, x i) / 2|})
    (hQ0 : ∀ᵐ f ∂Q, f 0 = 0) :
    c * Q.real ({f : D 1 ℝ | K < ∑ i, (meshIncrement m f i) ^ 2} ∩
        {f : D 1 ℝ | f 0 = 0 ∧ f 1 = 0}) ≤
      Q.real {f : D 1 ℝ | ∃ t : I, √(K / 8) ≤ |f t|} := by
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  classical
  let ξ : D 1 ℝ → (Fin m → ℝ) := fun f => meshIncrement m f
  have hξ : Measurable ξ := measurable_meshIncrement m
  let r : ℝ := √(K / 8)
  let E : Set (D 1 ℝ) := {f | K < ∑ i, (ξ f i) ^ 2}
  let G : Set (D 1 ℝ) := {f | f 0 = 0 ∧ f 1 = 0}
  let U : Measure (Equiv.Perm (Fin m)) := uniformOn (univ : Set (Equiv.Perm (Fin m)))
  let B : (Fin m → ℝ) → Set (Equiv.Perm (Fin m)) :=
    fun x => {p | ∃ t : I, r ≤ |permutedPath x p t|}
  change c * Q.real (E ∩ G) ≤ Q.real {f : D 1 ℝ | ∃ t : I, r ≤ |f t|}
  have hU : IsProbabilityMeasure U := by
    dsimp only [U]
    infer_instance
  have hEm : MeasurableSet E := by
    have hsum : Measurable (fun f : D 1 ℝ => ∑ i : Fin m, (ξ f i) ^ 2) := by
      refine Finset.measurable_sum _ ?_
      intro i _
      exact ((measurable_pi_apply i).comp hξ).pow_const 2
    exact measurableSet_lt measurable_const hsum
  have hGm : MeasurableSet G := by
    have h0 : MeasurableSet {f : D 1 ℝ | f 0 = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage (measurable_eval (0 : I))
    have h1 : MeasurableSet {f : D 1 ℝ | f 1 = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage (measurable_eval (1 : I))
    exact h0.inter h1
  have hpoint : ∀ f ∈ E ∩ G, c ≤ (U (B (ξ f))).toReal := by
    intro f hf
    rcases hf with ⟨hfE, hf0, hf1⟩
    have hsum0 : ∑ i : Fin m, ξ f i = 0 := by
      rw [show ∑ i : Fin m, ξ f i = f 1 - f 0 from sum_meshIncrement_eq_sub hm f,
        hf1, hf0, sub_self]
    have hsub : {p : Equiv.Perm (Fin m) |
        ∃ t : I, √((∑ i, ξ f i ^ 2) / 8) ≤ |permutedPath (ξ f) p t - (∑ i, ξ f i) / 2|} ⊆
        B (ξ f) := by
      intro p hp
      obtain ⟨t, ht⟩ := hp
      rw [hsum0] at ht
      simp only [zero_div, sub_zero] at ht
      refine ⟨t, ?_⟩
      have hsqrt : √(K / 8) ≤ √((∑ i, ξ f i ^ 2) / 8) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hfE.le (by norm_num))
      exact le_trans hsqrt ht
    have hle := le_trans (henergy (x := ξ f)) (measure_mono hsub)
    calc c = (ENNReal.ofReal c).toReal := (ENNReal.toReal_ofReal hc.le).symm
      _ ≤ (U (B (ξ f))).toReal := ENNReal.toReal_mono (measure_ne_top U (B (ξ f))) hle
  let S : Set (D 1 ℝ × Equiv.Perm (Fin m)) := {z | z.1 ∈ E ∩ G ∧ z.2 ∈ B (ξ z.1)}
  have hSm : MeasurableSet S := by
    have hsetEq : S = ⋃ p : Equiv.Perm (Fin m),
        (((E ∩ G) ∩ {f : D 1 ℝ | ∃ t : I, r ≤ |permutedPath (ξ f) p t|}) ×ˢ
          ({p} : Set (Equiv.Perm (Fin m)))) := by
      ext z
      obtain ⟨f, p⟩ := z
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_prod, Set.mem_inter_iff,
        Set.mem_singleton_iff, B]
      constructor
      · rintro ⟨hEG, hpB⟩
        exact ⟨p, ⟨hEG, hpB⟩, rfl⟩
      · rintro ⟨p', ⟨hEG, hpB⟩, hp'⟩
        subst hp'
        exact ⟨hEG, hpB⟩
    rw [hsetEq]
    apply MeasurableSet.iUnion
    intro p
    have hfib : MeasurableSet {f : D 1 ℝ | ∃ t : I, r ≤ |permutedPath (ξ f) p t|} :=
      measurableSet_exists_abs_permutedPath hξ p r
    exact ((hEm.inter hGm).inter hfib).prod MeasurableSet.of_discrete
  let H : D 1 ℝ × Equiv.Perm (Fin m) → ℝ :=
    S.indicator (1 : D 1 ℝ × Equiv.Perm (Fin m) → ℝ)
  have hHmeas : Measurable H := Measurable.indicator measurable_const hSm
  have hHint : Integrable H (Q.prod U) :=
    Integrable.of_bound hHmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by
        by_cases hz : z ∈ S <;> simp [H, hz])
  have hinner : ∀ f : D 1 ℝ, ∫ p, H (f, p) ∂U =
      if f ∈ E ∩ G then (U (B (ξ f))).toReal else 0 := by
    intro f
    by_cases hf : f ∈ E ∩ G
    · have hpre : {p : Equiv.Perm (Fin m) | (f, p) ∈ S} = B (ξ f) := by
        ext p
        simp only [Set.mem_ofPred_eq, S]
        exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩
      have hH : (fun p => H (f, p)) =
          ({p : Equiv.Perm (Fin m) | (f, p) ∈ S}.indicator (1 : Equiv.Perm (Fin m) → ℝ)) := by
        funext p
        by_cases hp : (f, p) ∈ S <;> simp [H, hp]
      rw [hH, integral_indicator_one (MeasurableSet.of_discrete), hpre]
      simp [hf, Measure.real]
    · have hHzero : ∀ p, H (f, p) = 0 := by
        intro p
        have hnot : (f, p) ∉ S := fun h => hf h.1
        simp [H, hnot]
      simp [hHzero, hf]
  have hswap : ∫ f, ∫ p, H (f, p) ∂U ∂Q = ∫ p, ∫ f, H (f, p) ∂Q ∂U :=
    integral_integral_swap (μ := Q) (ν := U) hHint
  have hleft : c * Q.real (E ∩ G) =
      ∫ f, (E ∩ G).indicator (fun _ : D 1 ℝ => c) f ∂Q := by
    rw [integral_indicator_const c (hEm.inter hGm), smul_eq_mul, mul_comm]
  have hle_integrand :
      ∫ f, (E ∩ G).indicator (fun _ : D 1 ℝ => c) f ∂Q ≤
        ∫ f, ∫ p, H (f, p) ∂U ∂Q := by
    have hleft_meas : Measurable ((E ∩ G).indicator (fun _ : D 1 ℝ => c)) :=
      Measurable.indicator measurable_const (hEm.inter hGm)
    have hleft_int : Integrable ((E ∩ G).indicator (fun _ : D 1 ℝ => c)) Q :=
      Integrable.of_bound hleft_meas.aestronglyMeasurable c
        (Filter.Eventually.of_forall fun f => by
          by_cases hf : f ∈ E ∩ G
          · simp [Set.indicator, hf, abs_of_nonneg hc.le]
          · simp [Set.indicator, hf, hc.le])
    have hright_meas : AEStronglyMeasurable (fun f => ∫ p, H (f, p) ∂U) Q :=
      hHmeas.aestronglyMeasurable.integral_prod_right' (μ := Q) (ν := U)
    have hright_int : Integrable (fun f => ∫ p, H (f, p) ∂U) Q :=
      Integrable.of_bound hright_meas 1
        (Filter.Eventually.of_forall fun f => by
          have h := norm_integral_le_of_norm_le_const (μ := U)
            (f := fun p => H (f, p)) (C := 1)
            (Filter.Eventually.of_forall fun p => by
              by_cases hp : (f, p) ∈ S <;> simp [H, hp])
          simpa using h)
    refine integral_mono_ae hleft_int hright_int ?_
    filter_upwards with f
    rw [hinner f]
    by_cases hf : f ∈ E ∩ G
    · simp [Set.indicator, hf, hpoint f hf]
    · simp [Set.indicator, hf]
  have hp_bound : ∀ p : Equiv.Perm (Fin m),
      ∫ f, H (f, p) ∂Q ≤ Q.real {f : D 1 ℝ | ∃ t : I, r ≤ |f t|} := by
    intro p
    have hHp_measSet : MeasurableSet {f : D 1 ℝ | f ∈ E ∩ G ∧ p ∈ B (ξ f)} := by
      have hfib : MeasurableSet {f : D 1 ℝ | ∃ t : I, r ≤ |permutedPath (ξ f) p t|} :=
        measurableSet_exists_abs_permutedPath hξ p r
      change MeasurableSet ((E ∩ G) ∩
        {f : D 1 ℝ | ∃ t : I, r ≤ |permutedPath (ξ f) p t|})
      exact (hEm.inter hGm).inter hfib
    have hHp_eq : (fun f : D 1 ℝ => H (f, p)) =
        {f : D 1 ℝ | f ∈ E ∩ G ∧ p ∈ B (ξ f)}.indicator (1 : D 1 ℝ → ℝ) := by
      funext f
      by_cases h : (f, p) ∈ S
      · have h' : f ∈ {f : D 1 ℝ | f ∈ E ∩ G ∧ p ∈ B (ξ f)} := h
        rw [show H (f, p) = 1 from Set.indicator_of_mem h _]
        rw [Set.indicator_of_mem h']
        rfl
      · have h' : f ∉ {f : D 1 ℝ | f ∈ E ∩ G ∧ p ∈ B (ξ f)} := h
        rw [show H (f, p) = 0 from Set.indicator_of_notMem h _]
        rw [Set.indicator_of_notMem h']
    have hint_Hp : ∫ f, H (f, p) ∂Q =
        Q.real {f : D 1 ℝ | f ∈ E ∩ G ∧ p ∈ B (ξ f)} := by
      rw [hHp_eq, integral_indicator_one hHp_measSet]
    rw [hint_Hp]
    let φp : D 1 ℝ → (Fin m → ℝ) := fun f => ξ f ∘ p
    have hφp : Measurable φp := (measurable_comp_equivPerm p).comp hξ
    let Tset : Set (Fin m → ℝ) :=
      {x | K < ∑ i, x i ^ 2 ∧ ∃ t : I, r ≤ |permutedPath x 1 t|}
    have hTset : MeasurableSet Tset := by
      have hsum : Measurable (fun x : Fin m → ℝ => ∑ i : Fin m, x i ^ 2) := by
        refine Finset.measurable_sum _ ?_
        intro i _
        exact (measurable_pi_apply i).pow_const 2
      have hE' : MeasurableSet {x : Fin m → ℝ | K < ∑ i : Fin m, x i ^ 2} :=
        measurableSet_lt measurable_const hsum
      have hB' : MeasurableSet {x : Fin m → ℝ | ∃ t : I, r ≤ |permutedPath x 1 t|} :=
        measurableSet_exists_abs_permutedPath (x := fun x : Fin m → ℝ => x) measurable_id 1 r
      exact hE'.inter hB'
    have hsub : {f : D 1 ℝ | f ∈ E ∩ G ∧ p ∈ B (ξ f)} ⊆ φp ⁻¹' Tset := by
      intro f hf
      rcases hf with ⟨⟨hfE, hfG⟩, hpB⟩
      have hsum_eq : ∑ i : Fin m, (φp f i) ^ 2 = ∑ i : Fin m, (ξ f i) ^ 2 := by
        dsimp only [φp]
        exact Equiv.sum_comp p (fun i : Fin m => (ξ f i) ^ 2)
      have hpath : permutedPath (φp f) 1 = permutedPath (ξ f) p := by
        dsimp only [φp]
        exact (permutedPath_eq_permutedPath_comp (ξ f) p).symm
      refine ⟨?_, ?_⟩
      · show K < ∑ i : Fin m, (φp f i) ^ 2
        rw [hsum_eq]
        exact hfE
      · obtain ⟨t, ht⟩ := hpB
        refine ⟨t, ?_⟩
        rw [hpath]
        exact ht
    have hmap1 : Q.real {f : D 1 ℝ | f ∈ E ∩ G ∧ p ∈ B (ξ f)} ≤ Q.real (φp ⁻¹' Tset) :=
      measureReal_mono hsub
    have hmap2 : Q.real (φp ⁻¹' Tset) = (Q.map φp).real Tset :=
      (map_measureReal_apply hφp hTset).symm
    have hEXp : Q.map φp = Q.map ξ := by
      simpa [φp, ξ] using hQ.map_meshIncrement_comp_perm hT hX hint m p
    have hmap3 : (Q.map φp).real Tset = (Q.map ξ).real Tset := by rw [hEXp]
    have hmap4 : (Q.map ξ).real Tset = Q.real (ξ ⁻¹' Tset) :=
      map_measureReal_apply hξ hTset
    have htail : Q.real (ξ ⁻¹' Tset) ≤ Q.real {f : D 1 ℝ | ∃ t : I, r ≤ |f t|} := by
      let Z : Set (D 1 ℝ) := {f | f 0 = 0 ∧ f 1 = 0}
      have hGood_ae : ∀ᵐ f ∂Q, f ∈ Z := by
        filter_upwards [hQ0, hQ.terminal] with f h0 h1
        exact ⟨h0, h1⟩
      have hZ_zero : Q.real Zᶜ = 0 := by
        have h0 : Q Zᶜ = 0 := ae_iff.mp hGood_ae
        change (Q Zᶜ).toReal = 0
        rw [h0]
        simp
      have hsub1 : ξ ⁻¹' Tset ⊆ (ξ ⁻¹' Tset ∩ Z) ∪ Zᶜ := by
        intro f hf
        by_cases hz : f ∈ Z
        · exact Or.inl ⟨hf, hz⟩
        · exact Or.inr hz
      have hsub2 : (ξ ⁻¹' Tset ∩ Z) ⊆ {f : D 1 ℝ | ∃ t : I, r ≤ |f t|} := by
        intro f hf
        rcases hf with ⟨hfT, hfZ⟩
        obtain ⟨_, ⟨t, ht⟩⟩ := hfT
        exact exists_abs_eval_of_permutedPath_meshIncrement_one hfZ.1 ⟨t, ht⟩
      calc Q.real (ξ ⁻¹' Tset)
          ≤ Q.real ((ξ ⁻¹' Tset ∩ Z) ∪ Zᶜ) := measureReal_mono hsub1
        _ ≤ Q.real (ξ ⁻¹' Tset ∩ Z) + Q.real Zᶜ := measureReal_union_le _ _
        _ = Q.real (ξ ⁻¹' Tset ∩ Z) := by rw [hZ_zero, add_zero]
        _ ≤ Q.real {f : D 1 ℝ | ∃ t : I, r ≤ |f t|} := measureReal_mono hsub2
    calc Q.real {f : D 1 ℝ | f ∈ E ∩ G ∧ p ∈ B (ξ f)}
        ≤ Q.real (φp ⁻¹' Tset) := hmap1
      _ = (Q.map φp).real Tset := hmap2
      _ = (Q.map ξ).real Tset := hmap3
      _ = Q.real (ξ ⁻¹' Tset) := hmap4
      _ ≤ Q.real {f : D 1 ℝ | ∃ t : I, r ≤ |f t|} := htail
  have hfinal : ∫ p, ∫ f, H (f, p) ∂Q ∂U ≤ Q.real {f : D 1 ℝ | ∃ t : I, r ≤ |f t|} := by
    have hinner_int : Integrable (fun p : Equiv.Perm (Fin m) => ∫ f, H (f, p) ∂Q) U := by
      refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 ?_
      filter_upwards with p
      have h := norm_integral_le_of_norm_le_const (μ := Q)
        (f := fun f => H (f, p)) (C := 1)
        (Filter.Eventually.of_forall fun f => by
          by_cases hf : (f, p) ∈ S <;> simp [H, hf])
      simpa using h
    have hconst_int : Integrable
        (fun _ : Equiv.Perm (Fin m) => Q.real {f : D 1 ℝ | ∃ t : I, r ≤ |f t|}) U :=
      integrable_const _
    have hle := integral_mono_ae hinner_int hconst_int
      (Filter.Eventually.of_forall hp_bound)
    simpa [U] using hle
  calc c * Q.real (E ∩ G)
      = ∫ f, (E ∩ G).indicator (fun _ : D 1 ℝ => c) f ∂Q := hleft
    _ ≤ ∫ f, ∫ p, H (f, p) ∂U ∂Q := hle_integrand
    _ = ∫ p, ∫ f, H (f, p) ∂Q ∂U := hswap
    _ ≤ Q.real {f : D 1 ℝ | ∃ t : I, r ≤ |f t|} := hfinal


omit [IsProbabilityMeasure P] in
private lemma tendsto_permutedPath_skipFreeRow_integral [IsProbabilityMeasure P]
    (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) (F : D 1 ℝ →ᵇ ℝ) :
    Tendsto (fun m : ℕ =>
        (∫ f, ∫ p : Equiv.Perm (Fin (m ^ 5)),
            F (permutedPath (fun i : Fin (m ^ 5) =>
              ((skipFreeRow (m ^ 5) (meshIncrement m f) i : ℝ) - 1) / (m : ℝ) ^ 3) p)
            ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m ^ 5))))) ∂Q)
        - (∫ f, ∫ p : Equiv.Perm (Fin m),
            F (permutedPath (meshIncrement m f) p)
            ∂(uniformOn (univ : Set (Equiv.Perm (Fin m)))) ∂Q)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  classical
  let B : ℕ → ℝ := fun m =>
    ∫ f, ∫ p : Equiv.Perm (Fin m), F (permutedPath (meshIncrement m f) p)
      ∂(uniformOn (univ : Set (Equiv.Perm (Fin m)))) ∂Q
  let C : ℕ → ℝ := fun m =>
    ∫ f, ∫ p : Equiv.Perm (Fin (m ^ 5)),
      F (permutedPath (fun i : Fin (m ^ 5) =>
        ((skipFreeRow (m ^ 5) (meshIncrement m f) i : ℝ) - 1) / (m : ℝ) ^ 3) p)
      ∂(uniformOn (univ : Set (Equiv.Perm (Fin (m ^ 5))))) ∂Q
  suffices h : Tendsto (fun m : ℕ => C m - B m) atTop (𝓝 0) by
    simpa only [B, C] using h
  rw [Metric.tendsto_atTop]
  intro ε hε
  let MF : ℝ := ‖F‖
  let tol1 : ℝ := ε / 4
  let tolQ : ℝ := ε / (16 * (MF + 1))
  have htol1 : 0 < tol1 := by dsimp [tol1]; positivity
  have htolQ : 0 < tolQ := by
    dsimp [tolQ]
    positivity
  obtain ⟨c, hcpos, henergy⟩ := exists_le_measure_permutedPath_energy
  obtain ⟨K, hK1, hKtail⟩ :=
    exists_measure_exists_abs_eval_le Q (mul_pos hcpos htolQ)
  obtain ⟨δ, hδpos, Ncomp, hcomp⟩ :=
    exists_forall_abs_integral_permutedPath_sub_le F (K + 1) htol1
  let δ0 : ℝ := min δ 1
  have hδ0pos : 0 < δ0 := lt_min hδpos one_pos
  have hδ0le : δ0 ≤ δ := min_le_left _ _
  have hδ0le1 : δ0 ≤ 1 := min_le_right _ _
  let εclose : ℝ := δ0 / 2
  have hεclose : 0 < εclose := by dsimp [εclose]; positivity
  obtain ⟨Mrow, hMrow⟩ := exists_forall_skipFreeRow_close K hεclose
  have hneg_lim := tendsto_measureReal_negIncrement_bad hT hX hint hQ
    (δ := δ0 / 4) (by positivity)
  obtain ⟨Mneg, hMneg⟩ := Metric.tendsto_atTop.mp hneg_lim tolQ htolQ
  have hMneg_le : ∀ m ≥ Mneg,
      Q.real {f : D 1 ℝ | ∃ i : Fin m, meshIncrement m f i < -(δ0 / 4)} ≤ tolQ := by
    intro m hm
    have h := hMneg m hm
    rw [Real.dist_eq] at h
    have h' : |Q.real {f : D 1 ℝ | ∃ i : Fin m, meshIncrement m f i < -(δ0 / 4)}| < tolQ := by
      simpa using h
    have h'' : Q.real {f : D 1 ℝ | ∃ i : Fin m, meshIncrement m f i < -(δ0 / 4)} < tolQ := by
      rwa [abs_of_nonneg measureReal_nonneg] at h'
    exact h''.le
  let Nfinal : ℕ := max (max Ncomp Mrow) (max Mneg 1)
  refine ⟨Nfinal, fun m hm => ?_⟩
  have hmN : Ncomp ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hmMrow : Mrow ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hmMneg : Mneg ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm
  have hm1 : 1 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm
  have hmpos : 0 < m := lt_of_lt_of_le Nat.zero_lt_one hm1
  let U_m : Measure (Equiv.Perm (Fin m)) :=
    uniformOn (univ : Set (Equiv.Perm (Fin m)))
  let U_M : Measure (Equiv.Perm (Fin (m ^ 5))) :=
    uniformOn (univ : Set (Equiv.Perm (Fin (m ^ 5))))
  have hUm : IsProbabilityMeasure U_m := by dsimp only [U_m]; infer_instance
  have hUM : IsProbabilityMeasure U_M := by dsimp only [U_M]; infer_instance
  let ξ : D 1 ℝ → Fin m → ℝ := fun f => meshIncrement m f
  have hξmeas : Measurable ξ := measurable_meshIncrement m
  let y : D 1 ℝ → Fin (m ^ 5) → ℕ := fun f => skipFreeRow (m ^ 5) (ξ f)
  let ŷ : D 1 ℝ → Fin (m ^ 5) → ℝ := fun f i => ((y f i : ℝ) - 1) / (m : ℝ) ^ 3
  have hŷmeas : Measurable ŷ := by
    have hy : Measurable y := (measurable_skipFreeRow m (m ^ 5)).comp hξmeas
    exact (measurable_scaleNatRow ((m : ℝ) ^ 3)).comp hy
  let Bm : D 1 ℝ → ℝ := fun f =>
    ∫ p : Equiv.Perm (Fin m), F (permutedPath (ξ f) p) ∂U_m
  let Cm : D 1 ℝ → ℝ := fun f =>
    ∫ p : Equiv.Perm (Fin (m ^ 5)), F (permutedPath (ŷ f) p) ∂U_M
  have hBm_meas : AEStronglyMeasurable Bm Q := by
    have hjoint : Measurable (Function.uncurry
        (fun (f : D 1 ℝ) (p : Equiv.Perm (Fin m)) => F (permutedPath (ξ f) p))) := by
      apply measurable_of_discrete_snd
      intro p
      exact measurable_permutedPath_apply_fst ξ hξmeas p F
    exact hjoint.aestronglyMeasurable.integral_prod_right' (μ := Q) (ν := U_m)
  have hCm_meas : AEStronglyMeasurable Cm Q := by
    have hjoint : Measurable (Function.uncurry
        (fun (f : D 1 ℝ) (p : Equiv.Perm (Fin (m ^ 5))) =>
          F (permutedPath (ŷ f) p))) := by
      apply measurable_of_discrete_snd
      intro p
      exact measurable_permutedPath_apply_fst ŷ hŷmeas p F
    exact hjoint.aestronglyMeasurable.integral_prod_right' (μ := Q) (ν := U_M)
  have hBm_int : Integrable Bm Q :=
    Integrable.of_bound hBm_meas MF
      (Filter.Eventually.of_forall fun f => by
        simpa [Bm, MF, Real.norm_eq_abs] using
          integral_bcf_le_norm U_m F (fun p => permutedPath (ξ f) p))
  have hCm_int : Integrable Cm Q :=
    Integrable.of_bound hCm_meas MF
      (Filter.Eventually.of_forall fun f => by
        simpa [Cm, MF, Real.norm_eq_abs] using
          integral_bcf_le_norm U_M F (fun p => permutedPath (ŷ f) p))
  let A : Set (D 1 ℝ) :=
    {f | ∑ i, (ξ f i) ^ 2 ≤ K ∧ (∀ i : Fin m, -(δ0 / 4) ≤ ξ f i) ∧ f 0 = 0 ∧ f 1 = 0}
  have hAmeas : MeasurableSet A := by
    have hsum : Measurable (fun f : D 1 ℝ => ∑ i : Fin m, (ξ f i) ^ 2) := by
      refine Finset.measurable_sum _ ?_
      intro i _
      exact ((measurable_pi_apply i).comp hξmeas).pow_const 2
    have hsq_le : MeasurableSet {f : D 1 ℝ | ∑ i : Fin m, (ξ f i) ^ 2 ≤ K} :=
      measurableSet_le hsum measurable_const
    have haneg : MeasurableSet {f : D 1 ℝ | ∀ i : Fin m, -(δ0 / 4) ≤ ξ f i} := by
      have hset : {f : D 1 ℝ | ∀ i : Fin m, -(δ0 / 4) ≤ ξ f i} =
          ⋂ i : Fin m, {f : D 1 ℝ | -(δ0 / 4) ≤ ξ f i} := by
        ext f
        simp
      rw [hset]
      apply MeasurableSet.iInter
      intro i
      have hcoord : Measurable (fun f : D 1 ℝ => ξ f i) :=
        (measurable_pi_apply i).comp hξmeas
      exact measurableSet_le measurable_const hcoord
    have h0 : MeasurableSet {f : D 1 ℝ | f 0 = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage (measurable_eval (0 : I))
    have h1 : MeasurableSet {f : D 1 ℝ | f 1 = 0} :=
      (measurableSet_singleton (0 : ℝ)).preimage (measurable_eval (1 : I))
    have hset : A = ({f : D 1 ℝ | ∑ i : Fin m, (ξ f i) ^ 2 ≤ K} ∩
        {f : D 1 ℝ | ∀ i : Fin m, -(δ0 / 4) ≤ ξ f i}) ∩
        ({f : D 1 ℝ | f 0 = 0} ∩ {f : D 1 ℝ | f 1 = 0}) := by
      ext f
      simp [A, and_assoc]
    rw [hset]
    exact (hsq_le.inter haneg).inter (h0.inter h1)
  have hδ0close : εclose + 2 * max (δ0 / 4) 0 = δ0 := by
    have hmax : max (δ0 / 4) 0 = δ0 / 4 := max_eq_left (le_of_lt (by positivity : 0 < δ0 / 4))
    dsimp [εclose]
    rw [hmax]
    ring
  have hcomp_A : ∀ f ∈ A, |Cm f - Bm f| ≤ tol1 := by
    intro f hf
    rcases hf with ⟨hf_sq, hf_neg, hf0, hf1⟩
    have hx0 : ∑ i : Fin m, ξ f i = 0 := by
      rw [show ∑ i : Fin m, ξ f i = f 1 - f 0 from sum_meshIncrement_eq_sub hmpos f,
        hf1, hf0, sub_self]
    have hskip := hMrow m hmMrow (ξ f) hf_sq (δ0 / 4) hf_neg
    have hclose1 : |∑ i, ŷ f i| ≤ εclose := by
      simpa only [ŷ, y] using hskip.1
    have hclose2 : |∑ i, (ξ f i) ^ 2 - ∑ i, (ŷ f i) ^ 2| ≤ εclose := by
      simpa only [ŷ, y] using hskip.2.1
    have hclose3 : ∀ i : Fin (m ^ 5),
        |(if h : (i : ℕ) < m then ξ f ⟨i, h⟩ else 0) - ŷ f i| ≤
          εclose + 2 * max (δ0 / 4) 0 := by
      intro i
      simpa only [ŷ, y] using hskip.2.2 i
    have hle1 : |∑ i, ξ f i| ≤ K + 1 := by
      rw [hx0, abs_zero]
      linarith
    have hle2 : |∑ i, ŷ f i| ≤ K + 1 := by
      have hδ0half : εclose ≤ 1 := by
        dsimp [εclose]
        linarith
      linarith [hclose1, hδ0half, hK1]
    have hsq_x_le : ∑ i, (ξ f i) ^ 2 ≤ K + 1 := by linarith
    have hsq_y_le : ∑ i, (ŷ f i) ^ 2 ≤ K + 1 := by
      have hdiff := abs_le.mp hclose2
      have hδ0half : εclose ≤ 1 := by
        dsimp [εclose]
        linarith
      linarith
    have hεclose_le : εclose ≤ δ0 := by
      dsimp [εclose]
      linarith [hδ0pos]
    have hsumdiff : |∑ i, ξ f i - ∑ i, ŷ f i| ≤ δ0 := by
      rw [hx0, zero_sub, abs_neg]
      exact le_trans hclose1 hεclose_le
    have hsqdiff : |∑ i, (ξ f i) ^ 2 - ∑ i, (ŷ f i) ^ 2| ≤ δ0 :=
      le_trans hclose2 hεclose_le
    have hentry : ∀ i : Fin (m ^ 5),
        |(if h : (i : ℕ) < m then ξ f ⟨i, h⟩ else 0) - ŷ f i| ≤ δ0 := by
      intro i
      exact le_trans (hclose3 i) (le_of_eq hδ0close)
    have hmle : m ≤ m ^ 5 := by
      have h1 : 1 ≤ m := hm1
      calc m = m * 1 := (mul_one m).symm
        _ ≤ m * m ^ 4 := Nat.mul_le_mul_left m (one_le_pow₀ h1)
        _ = m ^ 5 := by ring
    have hsumdiffδ : |∑ i, ξ f i - ∑ i, ŷ f i| ≤ δ := le_trans hsumdiff hδ0le
    have hsqdiffδ : |∑ i, (ξ f i) ^ 2 - ∑ i, (ŷ f i) ^ 2| ≤ δ := le_trans hsqdiff hδ0le
    have hentryδ : ∀ i : Fin (m ^ 5),
        |(if h : (i : ℕ) < m then ξ f ⟨i, h⟩ else 0) - ŷ f i| ≤ δ :=
      fun i => le_trans (hentry i) hδ0le
    have h := hcomp m (m ^ 5) hmN hmle (ξ f) (ŷ f) hle1 hle2 hsq_x_le hsq_y_le
      hsumdiffδ hsqdiffδ hentryδ
    simpa [Bm, Cm, abs_sub_comm] using h
  have hcomp_notA : ∀ f ∉ A, |Cm f - Bm f| ≤ 2 * MF := by
    intro f _
    have hC := integral_bcf_le_norm U_M F (fun p => permutedPath (ŷ f) p)
    have hB := integral_bcf_le_norm U_m F (fun p => permutedPath (ξ f) p)
    have htri : |Cm f - Bm f| ≤ |Cm f| + |Bm f| := by
      rw [sub_eq_add_neg]
      simpa [abs_neg] using abs_add_le (Cm f) (-Bm f)
    calc |Cm f - Bm f| ≤ |Cm f| + |Bm f| := htri
      _ ≤ MF + MF := by
        apply add_le_add
        · simpa [Cm, MF] using hC
        · simpa [Bm, MF] using hB
      _ = 2 * MF := by ring
  have hAcompl_le : Q.real Aᶜ ≤ 2 * tolQ := by
    let BadNeg : Set (D 1 ℝ) := {f | ∃ i : Fin m, ξ f i < -(δ0 / 4)}
    let BadE : Set (D 1 ℝ) :=
      {f | K < ∑ i, (ξ f i) ^ 2} ∩ {f | f 0 = 0 ∧ f 1 = 0}
    let BadZ : Set (D 1 ℝ) := {f | ¬ (f 0 = 0 ∧ f 1 = 0)}
    have hsub : Aᶜ ⊆ BadNeg ∪ BadE ∪ BadZ := by
      intro f hf
      by_cases hZ : f 0 = 0 ∧ f 1 = 0
      · by_cases hneg : ∀ i : Fin m, -(δ0 / 4) ≤ ξ f i
        · have hsq : K < ∑ i, (ξ f i) ^ 2 := by
            apply lt_of_not_ge
            intro hle
            exact hf ⟨hle, hneg, hZ.1, hZ.2⟩
          exact Or.inl (Or.inr ⟨hsq, hZ⟩)
        · obtain ⟨i, hi⟩ := not_forall.mp hneg
          exact Or.inl (Or.inl ⟨i, lt_of_not_ge hi⟩)
      · exact Or.inr hZ
    have hneg_le : Q.real BadNeg ≤ tolQ := by
      simpa [BadNeg, ξ] using hMneg_le m hmMneg
    have hE_le : Q.real BadE ≤ tolQ := by
      have hQ0 : ∀ᵐ f ∂Q, f 0 = 0 := IsBridgeLaw.ae_zero hX hQ
      have hen := energy_measureReal_le hT hX hint hQ hmpos K hcpos henergy hQ0
      have h := le_trans hen hKtail
      have h2 : c * Q.real BadE ≤ c * tolQ := by
        simpa [BadE, ξ] using h
      exact le_of_mul_le_mul_left h2 hcpos
    have hZ_le : Q.real BadZ = 0 := by
      have hQ0 : ∀ᵐ f ∂Q, f 0 = 0 := IsBridgeLaw.ae_zero hX hQ
      have hZ_ae : ∀ᵐ f ∂Q, f ∈ ({f : D 1 ℝ | f 0 = 0 ∧ f 1 = 0} : Set (D 1 ℝ)) := by
        filter_upwards [hQ0, hQ.terminal] with f h0 h1
        exact ⟨h0, h1⟩
      have h0 : Q BadZ = 0 := by
        have := ae_iff.mp hZ_ae
        simpa [BadZ] using this
      change (Q BadZ).toReal = 0
      rw [h0]
      simp
    have h1 := measureReal_mono hsub (μ := Q)
    have h2 := measureReal_union_le (μ := Q) BadNeg BadE
    have h3 := measureReal_union_le (μ := Q) (BadNeg ∪ BadE) BadZ
    linarith
  have hCsubB : C m - B m = ∫ f, (Cm f - Bm f) ∂Q := by
    have hC_eq : C m = ∫ f, Cm f ∂Q := rfl
    have hB_eq : B m = ∫ f, Bm f ∂Q := rfl
    rw [hC_eq, hB_eq]
    exact (integral_sub hCm_int hBm_int).symm
  have h_abs_le : |C m - B m| ≤ ∫ f, |Cm f - Bm f| ∂Q := by
    rw [hCsubB]
    exact abs_integral_le_integral_abs
  let g : D 1 ℝ → ℝ := fun f => if f ∈ A then tol1 else 2 * MF
  have hg_meas : Measurable g :=
    Measurable.ite hAmeas measurable_const measurable_const
  have hg_int : Integrable g Q :=
    Integrable.of_bound hg_meas.aestronglyMeasurable (max tol1 (2 * MF))
      (Filter.Eventually.of_forall fun f => by
        by_cases hf : f ∈ A
        · simp only [g, ite_eq_left hf, Real.norm_eq_abs,
            abs_of_nonneg (show 0 ≤ tol1 by positivity)]
          exact le_max_left _ _
        · simp only [g, ite_eq_right hf, Real.norm_eq_abs,
            abs_of_nonneg (show 0 ≤ 2 * MF by positivity)]
          exact le_max_right _ _)
  have hdiff_int : Integrable (fun f : D 1 ℝ => |Cm f - Bm f|) Q :=
    (hCm_int.sub hBm_int).abs
  have hpt : ∀ᵐ f ∂Q, |Cm f - Bm f| ≤ g f := by
    filter_upwards with f
    by_cases hf : f ∈ A
    · simp only [g, ite_eq_left hf]
      exact hcomp_A f hf
    · simp only [g, ite_eq_right hf]
      exact hcomp_notA f hf
  have hint_le := integral_mono_ae hdiff_int hg_int hpt
  have hg_integral : ∫ f, g f ∂Q = Q.real A * tol1 + Q.real Aᶜ * (2 * MF) := by
    have hsplit : g = A.indicator (fun _ : D 1 ℝ => tol1) +
        Aᶜ.indicator (fun _ : D 1 ℝ => 2 * MF) := by
      funext f
      by_cases hf : f ∈ A <;> simp [g, Set.indicator, hf]
    have h1 : Integrable (A.indicator (fun _ : D 1 ℝ => tol1)) Q := by
      refine Integrable.of_bound
        (Measurable.indicator measurable_const hAmeas).aestronglyMeasurable tol1 ?_
      filter_upwards with f
      by_cases hf : f ∈ A
      · simp only [Set.indicator_of_mem hf, Real.norm_eq_abs]
        rw [abs_of_nonneg (show 0 ≤ tol1 by positivity)]
      · simp only [Set.indicator_of_notMem hf, Real.norm_eq_abs, abs_zero]
        exact le_of_lt htol1
    have h2 : Integrable (Aᶜ.indicator (fun _ : D 1 ℝ => 2 * MF)) Q := by
      refine Integrable.of_bound
        (Measurable.indicator measurable_const hAmeas.compl).aestronglyMeasurable (2 * MF) ?_
      filter_upwards with f
      by_cases hf : f ∈ Aᶜ
      · simp only [Set.indicator_of_mem hf, Real.norm_eq_abs]
        rw [abs_of_nonneg (show 0 ≤ 2 * MF by positivity)]
      · simp only [Set.indicator_of_notMem hf, Real.norm_eq_abs, abs_zero]
        positivity
    rw [hsplit]
    change ∫ f, (A.indicator (fun _ : D 1 ℝ => tol1) f +
        Aᶜ.indicator (fun _ : D 1 ℝ => 2 * MF) f) ∂Q =
      Q.real A * tol1 + Q.real Aᶜ * (2 * MF)
    rw [integral_add h1 h2, integral_indicator_const tol1 hAmeas,
      integral_indicator_const (2 * MF) hAmeas.compl]
    simp [smul_eq_mul, mul_comm]
  have hbound_int : ∫ f, g f ∂Q ≤ tol1 + 4 * MF * tolQ := by
    rw [hg_integral]
    have hA_le_one : Q.real A ≤ 1 := measureReal_le_one
    have h1 : Q.real A * tol1 ≤ tol1 := by
      have := mul_le_mul_of_nonneg_right hA_le_one (show 0 ≤ tol1 by positivity)
      simpa using this
    have h2 : Q.real Aᶜ * (2 * MF) ≤ (2 * tolQ) * (2 * MF) := by
      have hMF0 : 0 ≤ 2 * MF := by positivity
      exact mul_le_mul_of_nonneg_right hAcompl_le hMF0
    linarith
  have h4MF_tolQ : 4 * MF * tolQ ≤ ε / 4 := by
    have hMF0 : 0 ≤ MF := norm_nonneg F
    have hden : 0 < 16 * (MF + 1) := by positivity
    have hrewrite : 4 * MF * tolQ = (4 * MF * ε) / (16 * (MF + 1)) := by
      dsimp [tolQ]
      field_simp
    rw [hrewrite, div_le_iff₀ hden]
    nlinarith
  have hlt : |C m - B m| < ε := by
    calc |C m - B m| ≤ ∫ f, |Cm f - Bm f| ∂Q := h_abs_le
      _ ≤ ∫ f, g f ∂Q := hint_le
      _ ≤ tol1 + 4 * MF * tolQ := hbound_int
      _ ≤ ε / 4 + ε / 4 := by
        have h1 : tol1 = ε / 4 := rfl
        rw [h1]
        linarith [h4MF_tolQ]
      _ < ε := by linarith
  simpa [Real.dist_eq, sub_zero] using hlt

/-- Every bridge from `0` to `0` is the limit in law, for the Skorokhod topology, of the rescaled paths of
uniformly arranged random rows of degrees with sum one less than their number, whose degrees larger than
`1` tend uniformly to infinity. -/
theorem IsBridgeLaw.exists_tendsto_arrangedWords (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∃ ν : ∀ j : ℕ, Measure (Fin ((j + 1) ^ 5) → ℕ), (∀ j, IsProbabilityMeasure (ν j)) ∧
      (∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = (j + 1) ^ 5) ∧
      (∀ j, ∀ᵐ x ∂ν j, ∀ i, x i ≤ 1 ∨ j + 1 ≤ x i) ∧
      ∀ F : D 1 ℝ →ᵇ ℝ, Tendsto (fun j : ℕ =>
        ∫ ω, F (wordPath ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3) (arrangedWord ω.1 ω.2))
          ∂((ν j).prod (uniformOn (univ : Set (Equiv.Perm (Fin ((j + 1) ^ 5))))))) atTop
        (𝓝 (∫ f, F f ∂Q)) := by
  classical
  have : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  let ν : ∀ j : ℕ, Measure (Fin ((j + 1) ^ 5) → ℕ) := fun j =>
    Q.map (fun f : D 1 ℝ => skipFreeRow ((j + 1) ^ 5) (meshIncrement (j + 1) f))
  refine ⟨ν, ?_, ?_, ?_, ?_⟩
  · intro j
    dsimp only [ν]
    infer_instance
  · intro j
    have hmeas : Measurable (fun f : D 1 ℝ =>
        skipFreeRow ((j + 1) ^ 5) (meshIncrement (j + 1) f)) :=
      (measurable_skipFreeRow (j + 1) ((j + 1) ^ 5)).comp (measurable_meshIncrement (j + 1))
    rw [show ν j = Q.map (fun f : D 1 ℝ =>
        skipFreeRow ((j + 1) ^ 5) (meshIncrement (j + 1) f)) from rfl,
      ae_map_iff hmeas.aemeasurable MeasurableSet.of_discrete]
    filter_upwards with f
    exact sum_skipFreeRow (by
      have hpos : 0 < (j + 1) ^ 5 := by positivity
      exact Nat.succ_le_of_lt hpos) (meshIncrement (j + 1) f)
  · intro j
    have hmeas : Measurable (fun f : D 1 ℝ =>
        skipFreeRow ((j + 1) ^ 5) (meshIncrement (j + 1) f)) :=
      (measurable_skipFreeRow (j + 1) ((j + 1) ^ 5)).comp (measurable_meshIncrement (j + 1))
    rw [show ν j = Q.map (fun f : D 1 ℝ =>
        skipFreeRow ((j + 1) ^ 5) (meshIncrement (j + 1) f)) from rfl,
      ae_map_iff hmeas.aemeasurable MeasurableSet.of_discrete]
    filter_upwards with f
    intro i
    exact skipFreeRow_le_one_or (meshIncrement (j + 1) f) i
  · intro F
    let B : ℕ → ℝ := fun j =>
      ∫ f, ∫ p : Equiv.Perm (Fin (j + 1)),
        F (permutedPath (meshIncrement (j + 1) f) p)
        ∂(uniformOn (univ : Set (Equiv.Perm (Fin (j + 1))))) ∂Q
    let C : ℕ → ℝ := fun j =>
      ∫ f, ∫ p : Equiv.Perm (Fin ((j + 1) ^ 5)),
        F (permutedPath (fun i : Fin ((j + 1) ^ 5) =>
          ((skipFreeRow ((j + 1) ^ 5) (meshIncrement (j + 1) f) i : ℝ) - 1) /
            (((j + 1 : ℕ) : ℝ) ^ 3)) p)
        ∂(uniformOn (univ : Set (Equiv.Perm (Fin ((j + 1) ^ 5))))) ∂Q
    have hB : Tendsto B atTop (𝓝 (∫ f, F f ∂Q)) := by
      have h1 := (tendsto_permutedPath_meshIncrement_integral hX hQ F).comp
        (tendsto_add_atTop_nat 1)
      refine h1.congr' (Filter.Eventually.of_forall fun j => ?_)
      exact (integral_permutedPath_uniform_eq hT hX hint hQ (j + 1) F).symm
    have hCB : Tendsto (fun j : ℕ => C j - B j) atTop (𝓝 0) := by
      have h1 := (tendsto_permutedPath_skipFreeRow_integral hT hX hint hQ F).comp
        (tendsto_add_atTop_nat 1)
      refine h1.congr' (Filter.Eventually.of_forall fun j => ?_)
      dsimp only [B, C]
      rfl
    have hC : Tendsto C atTop (𝓝 (∫ f, F f ∂Q)) := by
      have hsum := hB.add hCB
      have hfun : (fun j : ℕ => B j + (C j - B j)) = C := by
        funext j
        ring
      rw [hfun] at hsum
      simpa using hsum
    have hJ : ∀ j, (∫ ω, F (wordPath ((j + 1) ^ 5) (((j : ℝ) + 1) ^ 3)
          (arrangedWord ω.1 ω.2))
          ∂((ν j).prod (uniformOn (univ : Set (Equiv.Perm (Fin ((j + 1) ^ 5))))))) = C j := by
      intro j
      have h := integral_wordPath_arrangedWord_eq Q (j + 1) F
      rw [show ν j = Q.map (fun f : D 1 ℝ =>
          skipFreeRow ((j + 1) ^ 5) (meshIncrement (j + 1) f)) from rfl]
      simpa [C, Nat.cast_add, Nat.cast_one] using h
    exact hC.congr' (Filter.Eventually.of_forall fun j => (hJ j).symm)

end LevyMaps
