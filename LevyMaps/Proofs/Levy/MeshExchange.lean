module

public import LevyMaps.Proofs.Levy.MeshIncrementBasic
public import LevyMaps.Proofs.Levy.BridgeExchange
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The increments of a bridge on a regular mesh are exchangeable
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple}
  {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}

/-- Pushing a measure with density forward is the same as weighting the source. -/
private lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {N : α → β} (hN : Measurable N) {ρ : β → ℝ≥0∞} (hρ : Measurable ρ) :
    (μ.map N).withDensity ρ = (μ.withDensity (ρ ∘ N)).map N := by
  ext s hs
  rw [withDensity_apply _ hs, Measure.map_apply hN hs, withDensity_apply _ (hN hs),
    setLIntegral_map hs hρ hN]
  rfl

/-- Lebesgue integral of a coordinatewise product over a finite power. -/
private theorem lintegral_pi_prod_gen {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] {k : ℕ} (f : Fin k → X → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin k → X, ∏ i, f i (x i) ∂(Measure.pi fun _ => μ) = ∏ i, ∫⁻ y, f i y ∂μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ)
      0).symm).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin k → X => ∏ i : Fin k, f i.succ (y i))
      (hf 0).aemeasurable (Finset.measurable_prod Finset.univ fun (i : Fin k) _ =>
        (hf i.succ).comp (measurable_pi_apply i)).aemeasurable,
      ih (fun i => f i.succ) fun i => hf i.succ]

/-- A finite power of a measure with density has the product density. -/
private theorem pi_withDensity_eq_fin {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [SigmaFinite μ] (ρ : X → ℝ≥0∞) (hρ : Measurable ρ) [SigmaFinite (μ.withDensity ρ)] (k : ℕ) :
    Measure.pi (fun _ : Fin k => μ.withDensity ρ) =
      (Measure.pi fun _ => μ).withDensity (fun x => ∏ i, ρ (x i)) := by
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : Fin k → X => ∏ i, ρ (x i)) =
      fun x => ∏ i, (s i).indicator ρ (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      exact Finset.prod_congr rfl fun i _ =>
        (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind, lintegral_pi_prod_gen μ _ fun i => hρ.indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), lintegral_indicator (hs i)]

/-- The mesh step `1 / (n + 1)`. -/
private noncomputable def meshStep (n : ℕ) : ℝ≥0 :=
  ⟨1 / ((n + 1 : ℕ) : ℝ), by positivity⟩

/-- The prefix time `n / (n + 1)`. -/
private noncomputable def meshPrefixTime (n : ℕ) : ℝ≥0 :=
  ⟨(n : ℝ) / ((n + 1 : ℕ) : ℝ), by positivity⟩

private lemma meshStep_coe (n : ℕ) : (meshStep n : ℝ) = 1 / ((n + 1 : ℕ) : ℝ) := rfl

private lemma meshPrefixTime_coe (n : ℕ) :
    (meshPrefixTime n : ℝ) = (n : ℝ) / ((n + 1 : ℕ) : ℝ) := rfl

private lemma meshStep_pos (n : ℕ) : 0 < meshStep n := by
  rw [← NNReal.coe_pos, meshStep_coe]
  positivity

private lemma meshPrefixTime_lt_one (n : ℕ) : (meshPrefixTime n : ℝ) < 1 := by
  rw [meshPrefixTime_coe]
  have hden : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_one hden]
  exact_mod_cast Nat.lt_succ_self n

private lemma meshPrefixTime_le_one (n : ℕ) : (meshPrefixTime n : ℝ) ≤ 1 :=
  (meshPrefixTime_lt_one n).le

private lemma meshPrefixTime_mem_Icc (n : ℕ) :
    (meshPrefixTime n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(meshPrefixTime n).coe_nonneg, meshPrefixTime_le_one n⟩

private lemma one_sub_meshPrefixTime (n : ℕ) :
    (1 : ℝ≥0) - meshPrefixTime n = meshStep n := by
  apply NNReal.eq
  have hle : meshPrefixTime n ≤ 1 := by
    rw [← NNReal.coe_le_coe]
    exact meshPrefixTime_le_one n
  rw [NNReal.coe_sub hle, meshStep_coe, meshPrefixTime_coe]
  have hden : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  push_cast
  ring

/-- The mesh point `k / (n + 1)` in `[0, n / (n + 1)]`. -/
private noncomputable def meshTime (n : ℕ) (k : Fin (n + 1)) : Set.Icc (0 : ℝ) (meshPrefixTime n : ℝ) :=
  ⟨(k : ℝ) / ((n + 1 : ℕ) : ℝ), by positivity, by
    have hk : (k : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ k.isLt
    exact div_le_div_of_nonneg_right hk (by positivity)⟩

private lemma meshTime_strictMono (n : ℕ) : StrictMono (meshTime n) := by
  intro i j hij
  change (i : ℝ) / ((n + 1 : ℕ) : ℝ) < (j : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hval : (i : ℝ) < (j : ℝ) := by
    exact_mod_cast (show (i : ℕ) < (j : ℕ) from hij)
  exact div_lt_div_of_pos_right hval (by positivity)

private lemma meshTime_zero_coe (n : ℕ) : (meshTime n 0 : ℝ) = 0 := by
  simp [meshTime]

private lemma meshTime_last_coe (n : ℕ) :
    (meshTime n (Fin.last n) : ℝ) = (meshPrefixTime n : ℝ) := rfl

private noncomputable def meshTimeNN (n : ℕ) (k : Fin (n + 1)) : ℝ≥0 :=
  ⟨(meshTime n k : ℝ), (meshTime n k).2.1⟩
private lemma meshTimeNN_zero (n : ℕ) : meshTimeNN n 0 = 0 := by
  apply NNReal.eq
  change (meshTime n 0 : ℝ) = (0 : ℝ)
  exact meshTime_zero_coe n

private lemma meshTimeNN_last (n : ℕ) : meshTimeNN n (Fin.last n) = meshPrefixTime n := by
  apply NNReal.eq
  change (meshTime n (Fin.last n) : ℝ) = (meshPrefixTime n : ℝ)
  exact meshTime_last_coe n

private lemma meshTimeNN_succ_sub (n : ℕ) (i : Fin n) :
    meshTimeNN n i.succ - meshTimeNN n i.castSucc = meshStep n := by
  apply NNReal.eq
  have hle : meshTimeNN n i.castSucc ≤ meshTimeNN n i.succ := by
    rw [← NNReal.coe_le_coe]
    exact (meshTime_strictMono n i.castSucc_lt_succ).le
  rw [NNReal.coe_sub hle, meshStep_coe]
  change (i.succ : ℝ) / ((n + 1 : ℕ) : ℝ) - (i.castSucc : ℝ) / ((n + 1 : ℕ) : ℝ) =
    1 / ((n + 1 : ℕ) : ℝ)
  have hsucc : (i.succ : ℝ) = (i : ℝ) + 1 := by
    change ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1
    push_cast
    ring
  have hcast : (i.castSucc : ℝ) = (i : ℝ) := rfl
  rw [hsucc, hcast]
  field_simp
  ring

/-- Increments of a path on `[0, n / (n + 1)]` along the mesh of step `1 / (n + 1)`. -/
private noncomputable def prefixIncrement (n : ℕ) (f : D (meshPrefixTime n : ℝ) ℝ) :
    Fin n → ℝ :=
  fun i => f (meshTime n i.succ) - f (meshTime n i.castSucc)

private lemma measurable_prefixIncrement (n : ℕ) : Measurable (prefixIncrement n) :=
  Measurable.of_eval fun _ => (measurable_eval _).sub (measurable_eval _)

private lemma projIcc_meshTime (n : ℕ) (k : Fin (n + 1)) :
    Set.projIcc 0 1 zero_le_one ((k : ℝ) / ((n + 1 : ℕ) : ℝ)) =
      ⟨(meshTime n k : ℝ), (meshTime n k).2.1,
        (meshTime n k).2.2.trans (meshPrefixTime_le_one n)⟩ := by
  have hx : (k : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hk : (k : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast Nat.le_of_lt_succ k.isLt
    calc
      (k : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) / ((n + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hk (by positivity)
      _ ≤ 1 := (meshPrefixTime_lt_one n).le
  rw [Set.projIcc_of_mem zero_le_one hx]
  rfl

private noncomputable def prefixTimeIcc (n : ℕ) : Set.Icc (0 : ℝ) 1 :=
  ⟨(meshPrefixTime n : ℝ), (meshPrefixTime n).coe_nonneg, meshPrefixTime_le_one n⟩

private lemma meshIncrement_castSucc (n : ℕ) (f : D 1 ℝ) (i : Fin n) :
    meshIncrement (n + 1) f (Fin.castSucc i) =
      prefixIncrement n (BGW.Skorokhod.restrict (meshPrefixTime_le_one n) f) i := by
  unfold meshIncrement prefixIncrement BGW.Skorokhod.restrict
  have harg1 : ((Fin.castSucc i : Fin (n + 1)) : ℝ) + 1 = (i.succ : ℝ) := by
    change ((i.val : ℝ) + 1) = ((i.val + 1 : ℕ) : ℝ)
    push_cast
    ring
  have harg0 : ((Fin.castSucc i : Fin (n + 1)) : ℝ) = (i.castSucc : ℝ) := rfl
  rw [harg1, harg0, projIcc_meshTime n i.succ, projIcc_meshTime n i.castSucc]
  rfl

private lemma meshIncrement_last (n : ℕ) (f : D 1 ℝ) :
    meshIncrement (n + 1) f (Fin.last n) = f 1 - f (prefixTimeIcc n) := by
  unfold meshIncrement
  have hhi : (((Fin.last n : Fin (n + 1)) : ℝ) + 1) / ((n + 1 : ℕ) : ℝ) = 1 := by
    have hlast : ((Fin.last n : Fin (n + 1)) : ℝ) = (n : ℝ) := rfl
    rw [hlast]
    have hden : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring]
    exact div_self hden
  have hlo : ((Fin.last n : Fin (n + 1)) : ℝ) / ((n + 1 : ℕ) : ℝ) =
      (meshPrefixTime n : ℝ) := rfl
  rw [hhi, hlo]
  congr 1
  · apply congrArg f
    apply Subtype.ext
    rw [Set.projIcc_of_mem zero_le_one (by norm_num : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1)]
    rfl
  · rw [Set.projIcc_of_mem zero_le_one (meshPrefixTime_mem_Icc n)]
    rfl

private lemma sum_fin_sub_succ {M : Type*} [AddCommGroup M] {n : ℕ} (F : Fin (n + 1) → M) :
    ∑ i : Fin n, (F i.succ - F i.castSucc) = F (Fin.last n) - F 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast (i : Fin n) : (Fin.castSucc i).succ = (i.succ).castSucc := rfl
    have hsum : ∑ i : Fin n, (F (Fin.castSucc i).succ - F (Fin.castSucc i).castSucc) =
        ∑ i : Fin n, (F (i.succ.castSucc) - F (i.castSucc.castSucc)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hcast i]
    rw [hsum]
    have hih := ih (fun j : Fin (n + 1) => F j.castSucc)
    rw [hih]
    have hlast : (Fin.last n : Fin (n + 1)).succ = Fin.last (n + 1) := rfl
    have h0 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := rfl
    rw [hlast, h0]
    abel

private lemma sum_meshIncrement_castSucc (n : ℕ) (f : D 1 ℝ) :
    ∑ i : Fin n, meshIncrement (n + 1) f (Fin.castSucc i) =
      f (prefixTimeIcc n) - f 0 := by
  let F : Fin (n + 1) → ℝ := fun k =>
    f (Set.projIcc 0 1 zero_le_one ((k : ℝ) / ((n + 1 : ℕ) : ℝ)))
  have h := sum_fin_sub_succ F
  have hFlast : F (Fin.last n) = f (prefixTimeIcc n) := by
    simp only [F]
    congr 1
    apply Subtype.ext
    have hx : ((Fin.last n : Fin (n + 1)) : ℝ) / ((n + 1 : ℕ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
      change (meshPrefixTime n : ℝ) ∈ Set.Icc (0 : ℝ) 1
      exact meshPrefixTime_mem_Icc n
    rw [Set.projIcc_of_mem zero_le_one hx]
    rfl
  have hF0 : F 0 = f 0 := by
    simp only [F]
    congr 1
    apply Subtype.ext
    have h0 : ((0 : Fin (n + 1)) : ℝ) / ((n + 1 : ℕ) : ℝ) = 0 := by simp
    rw [h0, Set.projIcc_of_mem zero_le_one (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1)]
    rfl
  rw [hFlast, hF0] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  unfold meshIncrement
  have hsucc : (i.succ : ℝ) = (i.castSucc : ℝ) + 1 := by
    change ((i.val + 1 : ℕ) : ℝ) = (i.val : ℝ) + 1
    push_cast
    ring
  simp only [F, hsucc]


/-- The vector of `n` first increments, completed by the negative of the sum. -/
private def extendVec (n : ℕ) (y : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc y (-∑ i, y i)

private lemma extendVec_castSucc (n : ℕ) (y : Fin n → ℝ) (i : Fin n) :
    extendVec n y (Fin.castSucc i) = y i := by
  simp [extendVec]

private lemma extendVec_last (n : ℕ) (y : Fin n → ℝ) :
    extendVec n y (Fin.last n) = -∑ i, y i := by
  simp [extendVec]

private lemma sum_extendVec (n : ℕ) (y : Fin n → ℝ) :
    ∑ j : Fin (n + 1), extendVec n y j = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp [extendVec]

/-- A vector `v` with zero sum and given first `n` coordinates is `extendVec n`. -/
private lemma extendVec_unique (n : ℕ) (y : Fin n → ℝ) (v : Fin (n + 1) → ℝ)
    (hsum : ∑ j, v j = 0) (hcast : ∀ i, v (Fin.castSucc i) = y i) :
    v = extendVec n y := by
  funext j
  refine Fin.lastCases ?_ ?_ j
  · rw [Fin.sum_univ_castSucc] at hsum
    have hfirst : (∑ i : Fin n, v i.castSucc) = ∑ i, y i :=
      Finset.sum_congr rfl fun i _ => hcast i
    rw [hfirst] at hsum
    rw [extendVec_last]
    linarith
  · intro i
    rw [hcast i, extendVec_castSucc]

/-- Reindexing coordinates by a permutation. -/
private def permuteVector {k : ℕ} (p : Equiv.Perm (Fin k)) (v : Fin k → ℝ) : Fin k → ℝ :=
  fun i => v (p i)

private lemma measurable_permuteVector {k : ℕ} (p : Equiv.Perm (Fin k)) :
    Measurable (permuteVector p) :=
  Measurable.of_eval fun i => measurable_pi_apply (p i)

private lemma map_permuteVector_volume {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Measure.map (permuteVector σ) (volume : Measure (Fin k → ℝ)) = volume := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin k => ℝ) σ.symm).map_eq
  convert h using 2
  funext v i
  simp [permuteVector, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

/-- The map induced on the first `n` increments by a permutation of `Fin (n + 1)`. -/
private def meshPermMap (n : ℕ) (p : Equiv.Perm (Fin (n + 1))) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i => extendVec n y (p (Fin.castSucc i))

private lemma measurable_extendVec_eval (n : ℕ) (j : Fin (n + 1)) :
    Measurable (fun y : Fin n → ℝ => extendVec n y j) := by
  refine Fin.lastCases ?_ ?_ j
  · simp only [extendVec_last]
    exact (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i).neg
  · intro i
    simp only [extendVec_castSucc]
    exact measurable_pi_apply i

private lemma measurable_extendVec (n : ℕ) : Measurable (extendVec n) :=
  Measurable.of_eval fun j => measurable_extendVec_eval n j

private lemma measurable_extendVec_comp (n : ℕ) (p : Equiv.Perm (Fin (n + 1))) :
    Measurable (fun y : Fin n → ℝ => extendVec n y ∘ p) :=
  Measurable.of_eval fun j => measurable_extendVec_eval n (p j)

private lemma measurable_meshPermMap (n : ℕ) (p : Equiv.Perm (Fin (n + 1))) :
    Measurable (meshPermMap n p) :=
  Measurable.of_eval fun i => measurable_extendVec_eval n (p (Fin.castSucc i))

private lemma extendVec_meshPermMap (n : ℕ) (p : Equiv.Perm (Fin (n + 1))) (y : Fin n → ℝ) :
    extendVec n (meshPermMap n p y) = permuteVector p (extendVec n y) := by
  have hsum : ∑ j, permuteVector p (extendVec n y) j = 0 := by
    rw [show (∑ j, permuteVector p (extendVec n y) j) =
        ∑ j, extendVec n y j from Equiv.sum_comp p (fun j => extendVec n y j)]
    exact sum_extendVec n y
  have hcast : ∀ i, permuteVector p (extendVec n y) (Fin.castSucc i) =
      meshPermMap n p y i := fun i => rfl
  exact (extendVec_unique n (meshPermMap n p y) _ hsum hcast).symm

private lemma meshPermMap_mul (n : ℕ) (q p : Equiv.Perm (Fin (n + 1))) :
    meshPermMap n (q * p) = meshPermMap n p ∘ meshPermMap n q := by
  funext y i
  change extendVec n y ((q * p) (Fin.castSucc i)) =
    extendVec n (meshPermMap n q y) (p (Fin.castSucc i))
  rw [extendVec_meshPermMap n q y]
  rfl

/-- Replacing one coordinate of `y` by minus its total sum. -/
private noncomputable def replaceSum (n : ℕ) (i : Fin n) (y : Fin n → ℝ) : Fin n → ℝ :=
  Function.update y i (-∑ k, y k)

private lemma meshPermMap_swap_last_castSucc (n : ℕ) (i : Fin n) :
    meshPermMap n (Equiv.swap (Fin.last n) (Fin.castSucc i)) = replaceSum n i := by
  funext y j
  by_cases hji : j = i
  · rw [hji]
    change extendVec n y (Equiv.swap (Fin.last n) (Fin.castSucc i) (Fin.castSucc i)) =
      Function.update y i (-∑ k, y k) i
    rw [Equiv.swap_apply_right, Function.update_self, extendVec_last]
  · change extendVec n y (Equiv.swap (Fin.last n) (Fin.castSucc i) (Fin.castSucc j)) =
      Function.update y i (-∑ k, y k) j
    rw [Function.update_of_ne hji]
    have hne1 : Fin.castSucc j ≠ Fin.castSucc i := by
      intro h
      exact hji (Fin.castSucc_inj.mp h)
    have hne2 : Fin.castSucc j ≠ Fin.last n := Fin.castSucc_ne_last j
    rw [Equiv.swap_apply_of_ne_of_ne hne2 hne1, extendVec_castSucc]

private lemma meshPermMap_swap_castSucc_castSucc (n : ℕ) (i j : Fin n) :
    meshPermMap n (Equiv.swap (Fin.castSucc i) (Fin.castSucc j)) =
      permuteVector (Equiv.swap i j) := by
  funext y k
  by_cases hki : k = i
  · rw [hki]
    change extendVec n y (Equiv.swap (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc i)) =
      y (Equiv.swap i j i)
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left, extendVec_castSucc]
  · by_cases hkj : k = j
    · rw [hkj]
      change extendVec n y (Equiv.swap (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc j)) =
        y (Equiv.swap i j j)
      rw [Equiv.swap_apply_right, Equiv.swap_apply_right, extendVec_castSucc]
    · change extendVec n y (Equiv.swap (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc k)) =
        y (Equiv.swap i j k)
      have hne1 : Fin.castSucc k ≠ Fin.castSucc i := by
        intro h
        exact hki (Fin.castSucc_inj.mp h)
      have hne2 : Fin.castSucc k ≠ Fin.castSucc j := by
        intro h
        exact hkj (Fin.castSucc_inj.mp h)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, extendVec_castSucc,
        Equiv.swap_apply_of_ne_of_ne hki hkj]

private lemma sum_update_eq_sum_erase {n : ℕ} (y : Fin n → ℝ) (i : Fin n) (c : ℝ) :
    ∑ j : Fin n, Function.update y i c j = c + ∑ j ∈ Finset.univ.erase i, y j := by
  rw [Finset.sum_update_of_mem (Finset.mem_univ i) y c, Finset.sdiff_singleton_eq_erase]

private lemma sum_replaceSum {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    ∑ j : Fin n, replaceSum n i y j = -y i := by
  rw [replaceSum, sum_update_eq_sum_erase]
  have h := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)
  linarith

private lemma prod_ofReal_replaceSum {n : ℕ} (q : ℝ → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    (∏ j : Fin n, ENNReal.ofReal (q (replaceSum n i y j))) =
      ENNReal.ofReal (q (-∑ k, y k)) *
        ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (q (y j)) := by
  let F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (q x)
  change ∏ j : Fin n, F (Function.update y i (-∑ k, y k) j) = _
  rw [← Finset.mul_prod_erase Finset.univ
      (fun j => F (Function.update y i (-∑ k, y k) j)) (Finset.mem_univ i)]
  have h1 : F (Function.update y i (-∑ k, y k) i) = F (-∑ k, y k) := by
    simp
  rw [h1]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  simp [F, Function.update_of_ne hji]

private lemma density_replaceSum {n : ℕ} (q : ℝ → ℝ) (hq : ∀ x, 0 ≤ q x) (c : ℝ)
    (y : Fin n → ℝ) (i : Fin n) :
    (∏ j : Fin n, ENNReal.ofReal (q (replaceSum n i y j))) *
      ENNReal.ofReal (q (-(∑ j : Fin n, replaceSum n i y j)) / c) =
    (∏ j : Fin n, ENNReal.ofReal (q (y j))) *
      ENNReal.ofReal (q (-(∑ j : Fin n, y j)) / c) := by
  set S : ℝ := ∑ k, y k
  set L : Fin n → ℝ := replaceSum n i y
  have hsumL : ∑ j, L j = -y i := sum_replaceSum y i
  have hprodL : (∏ j, ENNReal.ofReal (q (L j))) =
      ENNReal.ofReal (q (-S)) * ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (q (y j)) := by
    simpa [L, S, replaceSum] using prod_ofReal_replaceSum q y i
  have hprodY : (∏ j, ENNReal.ofReal (q (y j))) =
      ENNReal.ofReal (q (y i)) * ∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (q (y j)) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ENNReal.ofReal (q (y j)))
      (Finset.mem_univ i)]
  have hbridge : ENNReal.ofReal (q (-S)) * ENNReal.ofReal (q (y i) / c) =
      ENNReal.ofReal (q (y i)) * ENNReal.ofReal (q (-S) / c) := by
    calc
      ENNReal.ofReal (q (-S)) * ENNReal.ofReal (q (y i) / c)
          = ENNReal.ofReal (q (-S) * (q (y i) / c)) :=
              (ENNReal.ofReal_mul (hq (-S))).symm
      _ = ENNReal.ofReal ((q (y i) / c) * q (-S)) := by rw [mul_comm]
      _ = ENNReal.ofReal (q (y i) * (q (-S) / c)) := by
            congr 1
            rw [div_eq_mul_inv, div_eq_mul_inv]
            ring
      _ = ENNReal.ofReal (q (y i)) * ENNReal.ofReal (q (-S) / c) :=
            ENNReal.ofReal_mul (hq (y i))
  rw [hprodL, hsumL, neg_neg, hprodY]
  rw [mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (q (y j)))
    (ENNReal.ofReal (q (y i) / c)), ← mul_assoc]
  rw [hbridge]
  rw [mul_assoc, mul_comm (ENNReal.ofReal (q (-S) / c))
    (∏ j ∈ Finset.univ.erase i, ENNReal.ofReal (q (y j))), ← mul_assoc]

private lemma det_updateRow_neg_one {n : ℕ} (i : Fin n) :
    (Matrix.updateRow (1 : Matrix (Fin n) (Fin n) ℝ) i (fun _ => -1)).det = -1 := by
  let A : Matrix (Fin n) (Fin n) ℝ := 1
  have h := Matrix.det_updateRow_sum A i (fun _ => (-1 : ℝ))
  have hrow : (∑ k : Fin n, (-1 : ℝ) • A k) = fun _ => -1 := by
    funext j
    simp [A, Matrix.one_apply, Finset.sum_apply]
  rw [hrow] at h
  simpa [A] using h

private lemma toLin'_updateRow_eq_replaceSum {n : ℕ} (i : Fin n) :
    Matrix.toLin' (Matrix.updateRow (1 : Matrix (Fin n) (Fin n) ℝ) i (fun _ => -1)) =
      replaceSum n i := by
  funext y
  rw [Matrix.toLin'_apply]
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Matrix.mulVec, dotProduct, Matrix.updateRow_self, replaceSum,
      Function.update_self]
    rw [← Finset.mul_sum]
    simp
  · simp only [Matrix.mulVec, dotProduct, Matrix.updateRow_ne hji, Matrix.one_apply,
      replaceSum, Function.update_of_ne hji]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [hkj.symm]
    · simp

private lemma volume_map_replaceSum (n : ℕ) (i : Fin n) :
    Measure.map (replaceSum n i) (volume : Measure (Fin n → ℝ)) = volume := by
  let M : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.updateRow (1 : Matrix (Fin n) (Fin n) ℝ) i (fun _ => -1)
  have hMdet : M.det = -1 := det_updateRow_neg_one i
  have hMne : M.det ≠ 0 := by rw [hMdet]; norm_num
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hMne
  rw [hMdet] at hmap
  have hfun : Matrix.toLin' M = replaceSum n i := toLin'_updateRow_eq_replaceSum i
  rw [hfun] at hmap
  simpa using hmap

private lemma measurable_replaceSum (n : ℕ) (i : Fin n) : Measurable (replaceSum n i) := by
  rw [← toLin'_updateRow_eq_replaceSum i]
  exact (LinearMap.continuous_of_finiteDimensional _).measurable

private lemma map_withDensity_eq_of_comp_eq {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {T : α → α} (hT : Measurable T) (hμT : μ.map T = μ)
    {w : α → ℝ≥0∞} (hw : Measurable w) (hcomp : w ∘ T = w) :
    (μ.withDensity w).map T = μ.withDensity w := by
  calc
    (μ.withDensity w).map T = (μ.withDensity (w ∘ T)).map T := by rw [hcomp]
    _ = (μ.map T).withDensity w := (map_withDensity_comp μ hT hw).symm
    _ = μ.withDensity w := by rw [hμT]


private lemma meshExchange_succ (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (n : ℕ) (hn : 1 ≤ n)
    (p : Equiv.Perm (Fin (n + 1))) :
    Q.map (fun f => meshIncrement (n + 1) f ∘ p) = Q.map (meshIncrement (n + 1)) := by
  let h : ℝ≥0 := meshStep n
  let a : ℝ≥0 := meshPrefixTime n
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ha0 : 0 < a := by
    change 0 < meshPrefixTime n
    rw [← NNReal.coe_pos, meshPrefixTime_coe]
    positivity
  have ha1 : (a : ℝ) < 1 := by
    change (meshPrefixTime n : ℝ) < 1
    exact meshPrefixTime_lt_one n
  have hhpos : 0 < h := by
    change 0 < meshStep n
    exact meshStep_pos n
  let qfun : ℝ → ℝ := fun x => transitionDensity X P h x
  have hq_cont : Continuous qfun := continuous_transitionDensity hint hhpos
  have hq_nonneg : ∀ x, 0 ≤ qfun x := fun x => transitionDensity_nonneg hX hint hhpos x
  let c0 : ℝ := transitionDensity X P 1 0
  have hc0 : 0 < c0 := transitionDensity_one_pos hT hX hint 0
  let first : D 1 ℝ → Fin n → ℝ :=
    fun f => prefixIncrement n (BGW.Skorokhod.restrict ha1.le f)
  have hfirst_meas : Measurable first :=
    (measurable_prefixIncrement n).comp (BGW.Skorokhod.measurable_restrict ha1.le)
  let ν : Measure ℝ := P.map (fun ω => DLoc.eval h (X ω))
  have hν_eq : ν = volume.withDensity (fun x => ENNReal.ofReal (qfun x)) := by
    change P.map (fun ω => DLoc.eval h (X ω)) =
      volume.withDensity (fun x => ENNReal.ofReal (transitionDensity X P h x))
    exact map_eval_eq_withDensity hX hint hhpos
  let prodDensity : (Fin n → ℝ) → ℝ≥0∞ :=
    fun y => ∏ i : Fin n, ENNReal.ofReal (qfun (y i))
  let w : (Fin n → ℝ) → ℝ≥0∞ :=
    fun y => ENNReal.ofReal (qfun (-(∑ i : Fin n, y i)) / c0)
  let μ : Measure (Fin n → ℝ) := (Measure.pi (fun _ : Fin n => ν)).withDensity w
  let d : (Fin n → ℝ) → ℝ≥0∞ := fun y => prodDensity y * w y
  have hq_meas : Measurable (fun x : ℝ => ENNReal.ofReal (qfun x)) :=
    ENNReal.measurable_ofReal.comp hq_cont.measurable
  have hprod_meas : Measurable prodDensity :=
    Finset.measurable_prod Finset.univ fun i _ => hq_meas.comp (measurable_pi_apply i)
  have hsum_cont : Continuous (fun y : Fin n → ℝ => ∑ i : Fin n, y i) :=
    continuous_finsetSum Finset.univ fun i _ => continuous_apply i
  have hw_cont : Continuous (fun y : Fin n → ℝ => qfun (-(∑ i : Fin n, y i)) / c0) :=
    (hq_cont.comp hsum_cont.neg).div_const c0
  have hw_meas : Measurable w := ENNReal.measurable_ofReal.comp hw_cont.measurable
  have hd_meas : Measurable d := hprod_meas.mul hw_meas
  have hpi : Measure.pi (fun _ : Fin n => ν) =
      (volume : Measure (Fin n → ℝ)).withDensity prodDensity := by
    rw [hν_eq]
    have h := pi_withDensity_eq_fin (volume : Measure ℝ)
      (fun x => ENNReal.ofReal (qfun x)) hq_meas n
    rw [volume_pi]
    simpa [prodDensity] using h
  have hμ_eq : μ = (volume : Measure (Fin n → ℝ)).withDensity d := by
    change (Measure.pi (fun _ : Fin n => ν)).withDensity w =
      (volume : Measure (Fin n → ℝ)).withDensity (prodDensity * w)
    rw [hpi, ← withDensity_mul (volume : Measure (Fin n → ℝ)) hprod_meas hw_meas]
  let U : Ω → Fin n → ℝ := fun ω => prefixIncrement n (DLoc.restrict a (X ω))
  have hU_meas : Measurable U :=
    (measurable_prefixIncrement n).comp ((DLoc.measurable_restrict a).comp hX.measurable)
  let Z : Fin n → Ω → ℝ := fun i ω =>
    DLoc.eval (meshTimeNN n i.succ) (X ω) - DLoc.eval (meshTimeNN n i.castSucc) (X ω)
  have hZ_eq_U : ∀ ω i, Z i ω = U ω i := fun ω i => rfl
  have hmono : Monotone (meshTimeNN n) := by
    intro i j hij
    rw [← NNReal.coe_le_coe]
    exact (meshTime_strictMono n).monotone hij
  have hZindep : iIndepFun Z P := hX.indep n (meshTimeNN n) hmono
  have hZmeas (i : Fin n) : AEMeasurable (Z i) P :=
    (((DLoc.measurable_eval (meshTimeNN n i.succ)).comp hX.measurable).sub
      ((DLoc.measurable_eval (meshTimeNN n i.castSucc)).comp hX.measurable)).aemeasurable
  have hmap_U : P.map U = Measure.pi (fun _ : Fin n => ν) := by
    have hZlaw : P.map (fun ω => fun i => Z i ω) = Measure.pi (fun i => P.map (Z i)) :=
      (iIndepFun_iff_map_fun_eq_pi_map (fun i => hZmeas i)).mp hZindep
    have hUeq : U = fun ω => fun i => Z i ω := by
      funext ω i
      exact (hZ_eq_U ω i).symm
    rw [hUeq, hZlaw]
    congr 1
    funext i
    have hle : meshTimeNN n i.castSucc ≤ meshTimeNN n i.succ := by
      rw [← NNReal.coe_le_coe]
      exact (meshTime_strictMono n i.castSucc_lt_succ).le
    have hadd : meshTimeNN n i.castSucc + (meshTimeNN n i.succ - meshTimeNN n i.castSucc) =
        meshTimeNN n i.succ := add_tsub_cancel_of_le hle
    have hstat := (hX.stationary (meshTimeNN n i.castSucc)
      (meshTimeNN n i.succ - meshTimeNN n i.castSucc)).map_eq
    rw [hadd, meshTimeNN_succ_sub n i] at hstat
    exact hstat
  have hQ0 : ∀ᵐ f ∂Q, f 0 = 0 := by
    have hrestrict_meas : Measurable (fun ω : Ω => DLoc.restrict a (X ω)) :=
      (DLoc.measurable_restrict a).comp hX.measurable
    have hP0 : ∀ᵐ ω ∂P, DLoc.restrict a (X ω) (meshTime n 0) = 0 := by
      filter_upwards [hX.start] with ω hω
      change DLoc.eval (meshTimeNN n 0) (X ω) = 0
      rw [meshTimeNN_zero]
      simpa using hω
    have hη0 : ∀ᵐ ω ∂(P.withDensity (bridgeWeight X P a)),
        DLoc.restrict a (X ω) (meshTime n 0) = 0 := by
      rw [ae_withDensity_iff (measurable_bridgeWeight hX hint ha1)]
      filter_upwards [hP0] with ω hω _
      exact hω
    have hmeas0 : MeasurableSet {g : D (a : ℝ) ℝ | g (meshTime n 0) ∈ ({0} : Set ℝ)} :=
      (measurable_eval (meshTime n 0)) (measurableSet_singleton 0)
    have hbp0 : ∀ᵐ g ∂bridgePrefixLaw X P a, g (meshTime n 0) ∈ ({0} : Set ℝ) := by
      change ∀ᵐ g ∂((P.withDensity (bridgeWeight X P a)).map
        (fun ω => DLoc.restrict a (X ω))), g (meshTime n 0) ∈ ({0} : Set ℝ)
      rw [ae_map_iff hrestrict_meas.aemeasurable hmeas0]
      simpa only [Set.mem_singleton_iff] using hη0
    have hQrestrict0 : ∀ᵐ g ∂Q.map (BGW.Skorokhod.restrict ha1.le),
        g (meshTime n 0) ∈ ({0} : Set ℝ) := by
      rw [hQ.prefix_law a ha1 ha0]
      exact hbp0
    have hmeas0' : MeasurableSet {g : D (a : ℝ) ℝ | g (meshTime n 0) ∈ ({0} : Set ℝ)} :=
      (measurable_eval (meshTime n 0)) (measurableSet_singleton 0)
    rw [ae_map_iff (BGW.Skorokhod.measurable_restrict ha1.le).aemeasurable hmeas0'] at hQrestrict0
    filter_upwards [hQrestrict0] with f hf
    have hf' : (BGW.Skorokhod.restrict ha1.le f) (meshTime n 0) = 0 := by
      simpa only [Set.mem_singleton_iff] using hf
    have harg : (⟨(meshTime n 0 : ℝ), (meshTime n 0).2.1,
        (meshTime n 0).2.2.trans ha1.le⟩ : Set.Icc (0 : ℝ) 1) = 0 := by
      apply Subtype.ext
      exact meshTime_zero_coe n
    change f ⟨(meshTime n 0 : ℝ), (meshTime n 0).2.1,
      (meshTime n 0).2.2.trans ha1.le⟩ = 0 at hf'
    rwa [harg] at hf' 
  have hsum_ae : ∀ᵐ ω ∂P, ∑ i : Fin n, U ω i = DLoc.eval a (X ω) := by
    filter_upwards [hX.start] with ω hω
    have htel := sum_fin_sub_succ
      (fun k : Fin (n + 1) => DLoc.restrict a (X ω) (meshTime n k))
    have hleft : ∑ i : Fin n, U ω i =
        ∑ i : Fin n, (DLoc.restrict a (X ω) (meshTime n i.succ) -
          DLoc.restrict a (X ω) (meshTime n i.castSucc)) := rfl
    rw [hleft, htel]
    have hlast : DLoc.restrict a (X ω) (meshTime n (Fin.last n)) = DLoc.eval a (X ω) := by
      change DLoc.eval (meshTimeNN n (Fin.last n)) (X ω) = DLoc.eval a (X ω)
      rw [meshTimeNN_last]
    have hzero : DLoc.restrict a (X ω) (meshTime n 0) = DLoc.eval 0 (X ω) := by
      change DLoc.eval (meshTimeNN n 0) (X ω) = DLoc.eval 0 (X ω)
      rw [meshTimeNN_zero]
    rw [hlast, hzero, hω]
    simp
  have hweight : bridgeWeight X P a =ᵐ[P] w ∘ U := by
    filter_upwards [hsum_ae] with ω hsum
    simp only [Function.comp_apply, bridgeWeight, w]
    rw [show (1 : ℝ≥0) - a = h from one_sub_meshPrefixTime n, hsum]
  have hfirst_law : Q.map first = μ := by
    have hmap_first : Q.map first =
        (Q.map (BGW.Skorokhod.restrict ha1.le)).map (prefixIncrement n) := by
      rw [Measure.map_map (measurable_prefixIncrement n)
        (BGW.Skorokhod.measurable_restrict ha1.le)]
      rfl
    have hXr_meas : Measurable (fun ω : Ω => DLoc.restrict a (X ω)) :=
      (DLoc.measurable_restrict a).comp hX.measurable
    rw [hmap_first, hQ.prefix_law a ha1 ha0]
    rw [Measure.map_map (measurable_prefixIncrement n) hXr_meas]
    change (P.withDensity (bridgeWeight X P a)).map U = μ
    rw [withDensity_congr_ae hweight]
    rw [← map_withDensity_comp P hU_meas hw_meas]
    rw [hmap_U]
  have hQae : meshIncrement (n + 1) =ᵐ[Q] fun f => extendVec n (first f) := by
    filter_upwards [hQ.terminal, hQ0] with f hf1 hf0
    funext j
    refine Fin.lastCases ?_ ?_ j
    · rw [meshIncrement_last, extendVec_last]
      have hsum_first : ∑ i : Fin n, first f i = f (prefixTimeIcc n) - f 0 := by
        calc
          ∑ i : Fin n, first f i =
              ∑ i : Fin n, meshIncrement (n + 1) f (Fin.castSucc i) := by
                apply Finset.sum_congr rfl
                intro i _
                exact (meshIncrement_castSucc n f i).symm
          _ = f (prefixTimeIcc n) - f 0 := sum_meshIncrement_castSucc n f
      rw [hsum_first, hf0, hf1]
      ring
    · intro i
      rw [extendVec_castSucc]
      simpa only [first] using meshIncrement_castSucc n f i
  have hmesh_law : Q.map (meshIncrement (n + 1)) = μ.map (extendVec n) := by
    calc
      Q.map (meshIncrement (n + 1)) = Q.map (fun f => extendVec n (first f)) :=
        Measure.map_congr hQae
      _ = (Q.map first).map (extendVec n) :=
        (Measure.map_map (measurable_extendVec n) hfirst_meas).symm
      _ = μ.map (extendVec n) := by rw [hfirst_law]
  have hd_perm : ∀ σ : Equiv.Perm (Fin n), d ∘ permuteVector σ = d := by
    intro σ
    funext y
    simp only [Function.comp_apply, permuteVector, d, prodDensity, w]
    rw [Equiv.prod_comp σ (fun i => ENNReal.ofReal (qfun (y i))),
      Equiv.sum_comp σ (fun i => y i)]
  have hmu_perm_fix : ∀ σ : Equiv.Perm (Fin n), μ.map (permuteVector σ) = μ := by
    intro σ
    rw [hμ_eq]
    exact map_withDensity_eq_of_comp_eq (volume : Measure (Fin n → ℝ))
      (measurable_permuteVector σ) (map_permuteVector_volume σ) hd_meas (hd_perm σ)
  have hd_replace : ∀ i : Fin n, d ∘ replaceSum n i = d := by
    intro i
    funext y
    simp only [Function.comp_apply, d, prodDensity, w]
    exact density_replaceSum qfun hq_nonneg c0 y i
  have hmu_replace : ∀ i : Fin n, μ.map (replaceSum n i) = μ := by
    intro i
    rw [hμ_eq]
    exact map_withDensity_eq_of_comp_eq (volume : Measure (Fin n → ℝ))
      (measurable_replaceSum n i) (volume_map_replaceSum n i) hd_meas (hd_replace i)
  have hmu_swap : ∀ x y : Fin (n + 1), x ≠ y →
      μ.map (meshPermMap n (Equiv.swap x y)) = μ := by
    intro x y hxy
    by_cases hx : x = Fin.last n
    · subst x
      have hy : y ≠ Fin.last n := fun h => hxy h.symm
      obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hy
      rw [meshPermMap_swap_last_castSucc]
      exact hmu_replace i
    · by_cases hy : y = Fin.last n
      · subst y
        obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hx
        rw [Equiv.swap_comm, meshPermMap_swap_last_castSucc]
        exact hmu_replace i
      · obtain ⟨i, rfl⟩ := Fin.eq_castSucc_of_ne_last hx
        obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last hy
        rw [meshPermMap_swap_castSucc_castSucc]
        exact hmu_perm_fix (Equiv.swap i j)
  have hmu_meshPerm : ∀ q : Equiv.Perm (Fin (n + 1)), μ.map (meshPermMap n q) = μ := by
    intro q
    refine Equiv.Perm.swap_induction_on' q ?_ ?_
    · have h1 : meshPermMap n (1 : Equiv.Perm (Fin (n + 1))) = id := by
        funext y i
        simp [meshPermMap, extendVec_castSucc]
      rw [h1, Measure.map_id]
    · intro f x y hxy hf
      have hcomp := meshPermMap_mul n f (Equiv.swap x y)
      calc
        μ.map (meshPermMap n (f * Equiv.swap x y))
            = μ.map (meshPermMap n (Equiv.swap x y) ∘ meshPermMap n f) := by rw [hcomp]
        _ = (μ.map (meshPermMap n f)).map (meshPermMap n (Equiv.swap x y)) :=
              (Measure.map_map (measurable_meshPermMap n _)
                (measurable_meshPermMap n _)).symm
        _ = μ := by rw [hf, hmu_swap x y hxy]
  have hmu_extend_perm : ∀ q : Equiv.Perm (Fin (n + 1)),
      μ.map (fun y => extendVec n y ∘ q) = μ.map (extendVec n) := by
    intro q
    have hcomp : (fun y : Fin n → ℝ => extendVec n y ∘ q) =
        extendVec n ∘ meshPermMap n q := by
      funext y
      exact (extendVec_meshPermMap n q y).symm
    calc
      μ.map (fun y => extendVec n y ∘ q)
          = μ.map (extendVec n ∘ meshPermMap n q) := by rw [hcomp]
      _ = (μ.map (meshPermMap n q)).map (extendVec n) :=
            (Measure.map_map (measurable_extendVec n) (measurable_meshPermMap n q)).symm
      _ = μ.map (extendVec n) := by rw [hmu_meshPerm q]
  have hQae_p : (fun f : D 1 ℝ => meshIncrement (n + 1) f ∘ p) =ᵐ[Q]
      fun f => extendVec n (first f) ∘ p := by
    filter_upwards [hQae] with f hf
    rw [hf]
  calc
    Q.map (fun f => meshIncrement (n + 1) f ∘ p)
        = Q.map (fun f => extendVec n (first f) ∘ p) := Measure.map_congr hQae_p
    _ = Q.map ((fun y => extendVec n y ∘ p) ∘ first) := rfl
    _ = (Q.map first).map (fun y => extendVec n y ∘ p) :=
          (Measure.map_map (measurable_extendVec_comp n p) hfirst_meas).symm
    _ = μ.map (fun y => extendVec n y ∘ p) := by rw [hfirst_law]
    _ = μ.map (extendVec n) := hmu_extend_perm p
    _ = Q.map (meshIncrement (n + 1)) := hmesh_law.symm

/-- The law of the increments of a bridge from `0` to `0` on the mesh of step `1 / m` is invariant under
permutations. -/
theorem IsBridgeLaw.map_meshIncrement_comp_perm (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) (m : ℕ) (p : Equiv.Perm (Fin m)) :
    Q.map (fun f => meshIncrement m f ∘ p) = Q.map (meshIncrement m) := by
  by_cases hm : m < 2
  · have hp : p = 1 := by
      apply Equiv.ext
      intro i
      apply Fin.ext
      have hi : (i : ℕ) < 2 := lt_of_lt_of_le i.isLt hm.le
      have hpi : ((p i : Fin m) : ℕ) < 2 := lt_of_lt_of_le (p i).isLt hm.le
      omega
    subst p
    simp
  · have hm2 : 2 ≤ m := by omega
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hn : 1 ≤ n := by omega
    exact meshExchange_succ hT hX hint hQ n hn p

end LevyMaps
