module

public import LevyMaps.Proofs.Levy.MeshIncrementBasic
public import LevyMaps.Proofs.Levy.PermutedPath
public import BGW.Skorokhod.ExchangeableBlockBridgeAuxGrid
public import BGW.Skorokhod.TightnessMatching
public import BGW.Skorokhod.TightnessPartitions

/-!
# Increments of a path on a regular mesh
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Filter Topology BGW.Skorokhod
open scoped unitInterval

private lemma projIcc_eq_gridPoint {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    Set.projIcc 0 1 zero_le_one ((j : ℝ) / m) =
      BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m j := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h0 : (0 : ℝ) ≤ (j : ℝ) / m := by positivity
  have h1 : (j : ℝ) / m ≤ 1 := by
    rw [div_le_one hmR]
    exact_mod_cast hj
  have hmem : (j : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 := ⟨h0, h1⟩
  have hproj : Set.projIcc 0 1 zero_le_one ((j : ℝ) / m) =
      (⟨(j : ℝ) / m, hmem⟩ : unitInterval) :=
    Set.projIcc_of_mem (a := 0) (b := 1) (h := zero_le_one) (x := (j : ℝ) / m) hmem
  rw [hproj]
  apply Subtype.ext
  change (j : ℝ) / m = min 1 ((j : ℝ) / m)
  exact (min_eq_right h1).symm

private lemma meshIncrement_eq_gridPoint {m : ℕ} (hm : 0 < m) (f : D 1 ℝ) (i : Fin m) :
    meshIncrement m f i =
      f (BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m (i.val + 1)) -
        f (BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m i.val) := by
  unfold meshIncrement
  have h1 : Set.projIcc 0 1 zero_le_one (((i : ℝ) + 1) / m) =
      BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m (i.val + 1) := by
    have h := projIcc_eq_gridPoint hm (Nat.succ_le_of_lt i.isLt)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have h0 : Set.projIcc 0 1 zero_le_one ((i : ℝ) / m) =
      BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m i.val := by
    simpa using projIcc_eq_gridPoint hm i.isLt.le
  rw [h1, h0]

private lemma gridPoint_zero (m : ℕ) :
    BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m 0 = (0 : unitInterval) := by
  apply Subtype.ext
  simp [BGW.Skorokhod.ExchangeableBlockBridge.gridPoint]

private lemma sum_meshIncrement_eq {m : ℕ} (hm : 0 < m) (f : D 1 ℝ) (k : ℕ) (hk : k ≤ m) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), meshIncrement m f i) =
      f (BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m k) - f 0 := by
  let g : ℕ → ℝ := fun j => f (BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m j)
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < k), meshIncrement m f i) =
      ∑ j ∈ Finset.range k, (g (j + 1) - g j) := by
    rw [Finset.sum_filter]
    have hcongr : (∑ i : Fin m, if i.val < k then meshIncrement m f i else 0) =
        ∑ i : Fin m, if i.val < k then (g (i.val + 1) - g i.val) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs
      · exact meshIncrement_eq_gridPoint hm f i
      · rfl
    rw [hcongr]
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => if j < k then (g (j + 1) - g j) else 0) m]
    have hsub : Finset.range k ⊆ Finset.range m := Finset.range_mono hk
    have hsub_eq : (∑ j ∈ Finset.range m,
        (if j < k then (g (j + 1) - g j) else 0)) =
        ∑ j ∈ Finset.range k, (if j < k then (g (j + 1) - g j) else 0) := by
      symm
      refine Finset.sum_subset hsub ?_
      intro j _ hj
      have hjk : ¬ j < k := by simpa using hj
      simp [hjk]
    rw [hsub_eq]
    apply Finset.sum_congr rfl
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    simp [hjk]
  rw [hsum]
  rw [Finset.sum_range_sub g k]
  simp [g, gridPoint_zero]

private lemma permutedPath_meshIncrement_apply {m : ℕ} (hm : 0 < m) {f : D 1 ℝ} (h0 : f 0 = 0)
    (t : unitInterval) :
    permutedPath (meshIncrement m f) 1 t =
      BGW.Skorokhod.ExchangeableBlockBridge.gridProjection m f t := by
  let k : ℕ := ⌊(m : ℝ) * (t : ℝ)⌋₊
  have hk : k ≤ m := BGW.Skorokhod.ExchangeableBlockBridge.floor_le_grid m t
  have hperm : permutedPath (meshIncrement m f) 1 t =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k),
        meshIncrement m f i := by
    simp [permutedPath, k]
  calc
    permutedPath (meshIncrement m f) 1 t =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < k),
          meshIncrement m f i := hperm
    _ = f (BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m k) - f 0 :=
        sum_meshIncrement_eq hm f k hk
    _ = f (BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m k) := by rw [h0, sub_zero]
    _ = BGW.Skorokhod.ExchangeableBlockBridge.gridProjection m f t := rfl

private lemma dist_f_s_leftLim_le {f : D 1 ℝ} {a b s : unitInterval} {C : ℝ}
    (hb : b < a)
    (hblock : ∀ u : unitInterval, b ≤ u → u < a → dist (f s) (f u) ≤ C) :
    dist (f s) (Function.leftLim f a) ≤ C := by
  have htend : Tendsto (fun u : unitInterval => dist (f s) (f u))
      (𝓝[<] a) (𝓝 (dist (f s) (Function.leftLim f a))) :=
    (tendsto_const_nhds (x := f s)).dist ((isCadlag f).tendsto_nhdsLT_leftLim a)
  have hne : (𝓝[<] a).NeBot := nhdsLT_neBot_of_exists_lt ⟨b, hb⟩
  refine le_of_tendsto (hx := hne) htend ?_
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds hb).filter_mono nhdsWithin_le_nhds] with u hu1 hu2
  exact hblock u (le_of_lt hu2) hu1

/-- The step path with the increments of `f` on the mesh of step `1 / m` converges to `f` for the Skorokhod
topology, if `f` starts from `0`. -/
theorem tendsto_permutedPath_meshIncrement {f : D 1 ℝ} (h0 : f 0 = 0) :
    Tendsto (fun m : ℕ => permutedPath (meshIncrement m f) 1) atTop (𝓝 f) := by
  refine (BGW.Skorokhod.ExchangeableBlockBridge.tendsto_gridProjection f).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  apply BGW.Skorokhod.ext
  intro t
  exact (permutedPath_meshIncrement_apply hm h0 t).symm

/-- The negative increments on a fine mesh of a path without negative jumps are uniformly small. -/
theorem NoNegJump.eventually_neg_le_meshIncrement {f : D 1 ℝ} (hf : NoNegJump f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ i : Fin m, -ε ≤ meshIncrement m f i := by
  obtain ⟨r, p, hp0, hp1, hpmono, hosc⟩ :=
    BGW.Skorokhod.exists_partition_dist_le f zero_le_one (half_pos hε)
  have hrpos : 0 < r := by
    by_contra hnot
    have hr0 : r = 0 := Nat.eq_zero_of_not_pos hnot
    subst r
    have h01 : (0 : ℝ) = 1 := by
      calc
        (0 : ℝ) = p 0 := hp0.symm
        _ = p (Fin.last 0) := by rw [show (Fin.last 0 : Fin 1) = (0 : Fin 1) from rfl]
        _ = 1 := hp1
    norm_num at h01
  have hp_mem : ∀ j : Fin (r + 1), p j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j
    constructor
    · rw [← hp0]
      exact hpmono.monotone (Fin.zero_le j)
    · rw [← hp1]
      exact hpmono.monotone (Fin.le_last j)
  let q : Fin (r + 1) → unitInterval := fun j => ⟨p j, hp_mem j⟩
  let gaps : Finset ℝ := Finset.univ.image (fun j : Fin r => p j.succ - p j.castSucc)
  have hgaps : gaps.Nonempty := by
    refine ⟨p (⟨0, hrpos⟩ : Fin r).succ - p (⟨0, hrpos⟩ : Fin r).castSucc, ?_⟩
    exact Finset.mem_image.mpr ⟨⟨0, hrpos⟩, Finset.mem_univ _, rfl⟩
  let δ : ℝ := gaps.min' hgaps
  have hδpos : 0 < δ := by
    change 0 < gaps.min' hgaps
    have hmem := Finset.min'_mem gaps hgaps
    rw [Finset.mem_image] at hmem
    obtain ⟨j, _, hj⟩ := hmem
    rw [← hj]
    exact sub_pos.mpr (hpmono j.castSucc_lt_succ)
  have hδle : ∀ j : Fin r, δ ≤ p j.succ - p j.castSucc := by
    intro j
    exact Finset.min'_le gaps (p j.succ - p j.castSucc)
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)
  have hsmall : ∀ᶠ m : ℕ in atTop, 0 < m ∧ (1 : ℝ) / m < δ := by
    have hzero : Tendsto (fun m : ℕ => (1 : ℝ) / m) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [eventually_gt_atTop 0, hzero.eventually (Iio_mem_nhds hδpos)]
      with m hm hlt
    exact ⟨hm, hlt⟩
  filter_upwards [hsmall] with m hm
  obtain ⟨hmpos, hmlt⟩ := hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  intro i
  let x : unitInterval := BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m i.val
  let z : unitInterval := BGW.Skorokhod.ExchangeableBlockBridge.gridPoint m (i.val + 1)
  have hinc : meshIncrement m f i = f z - f x := by
    simpa [x, z] using meshIncrement_eq_gridPoint hmpos f i
  rw [hinc]
  have hx_coe : (x : ℝ) = (i : ℝ) / m := by
    simpa [x] using BGW.Skorokhod.ExchangeableBlockBridge.coe_gridPoint (n := m) (j := i.val) i.isLt.le
  have hz_coe : (z : ℝ) = ((i : ℝ) + 1) / m := by
    have h := BGW.Skorokhod.ExchangeableBlockBridge.coe_gridPoint (n := m) (j := i.val + 1)
      (Nat.succ_le_of_lt i.isLt)
    simpa [z, Nat.cast_add, Nat.cast_one] using h
  have hi_lt : (i : ℝ) < (m : ℝ) := by exact_mod_cast i.isLt
  have hx_nonneg : (0 : ℝ) ≤ (x : ℝ) := by
    rw [hx_coe]
    positivity
  have hx_lt_one : (x : ℝ) < 1 := by
    rw [hx_coe, div_lt_one hmR]
    exact hi_lt
  have hdiff : (z : ℝ) - (x : ℝ) = 1 / m := by
    rw [hx_coe, hz_coe]
    field_simp
    ring
  have hxz : (x : ℝ) ≤ (z : ℝ) := by
    have hnonneg : (0 : ℝ) ≤ (m : ℝ) := hmR.le
    rw [hx_coe, hz_coe]
    exact div_le_div_of_nonneg_right (by linarith) hnonneg
  obtain ⟨j, hxj, hxj'⟩ := BGW.Skorokhod.exists_halfOpen_partition_block
    (n := r) (t := p) (u := (x : ℝ))
    (by rw [hp0]; exact hx_nonneg) (by rw [hp1]; exact hx_lt_one)
  let a : unitInterval := q j.succ
  by_cases hz_block : (z : ℝ) < p j.succ
  · have hdist := hosc j x z hxj hxj' (le_trans hxj hxz) hz_block
    have habs : |f z - f x| ≤ ε / 2 := by
      simpa [Real.dist_eq, abs_sub_comm] using hdist
    have hlow : -(ε / 2) ≤ f z - f x := (abs_le.mp habs).1
    linarith
  · have haz : p j.succ ≤ (z : ℝ) := le_of_not_gt hz_block
    have hleft_dist : dist (f x) (Function.leftLim f a) ≤ ε / 2 := by
      refine dist_f_s_leftLim_le (f := f) (a := a) (b := q j.castSucc) (s := x) ?_ ?_
      · show q j.castSucc < q j.succ
        exact hpmono j.castSucc_lt_succ
      · intro u hu_b hu_a
        exact hosc j x u hxj hxj'
          (show p j.castSucc ≤ (u : ℝ) from hu_b)
          (show (u : ℝ) < p j.succ from hu_a)
    have hleft_le : f x - Function.leftLim f a ≤ ε / 2 := by
      have habs : |f x - Function.leftLim f a| ≤ ε / 2 := by
        simpa [Real.dist_eq] using hleft_dist
      exact (abs_le.mp habs).2
    by_cases hlast : j.val + 1 = r
    · have hpsucc : p j.succ = 1 := by
        have hj_eq : j.succ = Fin.last r := Fin.ext hlast
        rw [hj_eq, hp1]
      have hz_eq_a : z = a := by
        apply Subtype.ext
        have hz_le : (z : ℝ) ≤ 1 := z.property.2
        have ha_le : 1 ≤ (z : ℝ) := by
          simpa [hpsucc, a, q] using haz
        change (z : ℝ) = p j.succ
        rw [hpsucc]
        exact le_antisymm hz_le ha_le
      have hfz : f z = f a := congrArg f hz_eq_a
      have hno : Function.leftLim f a ≤ f a := hf a
      linarith
    · have hj'lt : j.val + 1 < r := by omega
      let j' : Fin r := ⟨j.val + 1, hj'lt⟩
      have hjc : j'.castSucc = j.succ := Fin.ext rfl
      have hz_next : (z : ℝ) < p j'.succ := by
        have hgap := hδle j'
        have hstep : (z : ℝ) - p j'.castSucc < 1 / m := by
          have hjc_coe : p j'.castSucc = p j.succ := by rw [hjc]
          calc
            (z : ℝ) - p j'.castSucc = (z : ℝ) - p j.succ := by rw [hjc_coe]
            _ < (z : ℝ) - (x : ℝ) := by linarith
            _ = 1 / m := hdiff
        linarith
      have hdist_right : dist (f a) (f z) ≤ ε / 2 := by
        refine hosc j' a z ?_ ?_ ?_ hz_next
        · change p j'.castSucc ≤ p j.succ
          rw [hjc]
        · have hstep : p j'.castSucc < p j'.succ := hpmono j'.castSucc_lt_succ
          simpa [hjc, a, q] using hstep
        · simpa [hjc, a, q] using haz
      have hright : f a - f z ≤ ε / 2 := by
        have habs : |f a - f z| ≤ ε / 2 := by
          simpa [Real.dist_eq] using hdist_right
        exact (abs_le.mp habs).2
      have hno : Function.leftLim f a ≤ f a := hf a
      linarith

end LevyMaps
