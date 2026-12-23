module

public import LevyMaps.Statements.PathLooptree
public import LevyMaps.Proofs.Theorem12.WordCodes
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# The rescaled path of a word of degrees

The infima, jumps and residuals of the step path of a word are those of the word.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open BGW.Skorokhod
open Set Filter Topology
open scoped unitInterval

private theorem isCadlag_floor_step_wordPath (n : ℕ) (v : ℕ → ℝ) :
    IsCadlag (fun t : Icc (0 : ℝ) 1 => v ⌊(n : ℝ) * t⌋₊) := by
  by_cases hn : n = 0
  · subst n
    simp
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let a : Icc (0 : ℝ) 1 → ℝ := fun t => n * t
  have ha : Continuous a := continuous_const.mul continuous_subtype_val
  have hmono : StrictMono a := fun s t h => mul_lt_mul_of_pos_left h hnpos
  constructor
  · intro t
    have ht : Tendsto a (𝓝[>] t) (𝓝[≥] (a t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using (hmono hs).le⟩
    have hfloor := (tendsto_floor_right_pure_floor (a t)).comp ht
    simpa only [ContinuousWithinAt, Function.comp_def, Int.floor_toNat, a] using
      (tendsto_pure_nhds (fun j : ℤ => v j.toNat) ⌊a t⌋).comp hfloor
  · intro t
    have ht : Tendsto a (𝓝[<] t) (𝓝[<] (a t)) :=
      tendsto_nhdsWithin_iff.mpr ⟨ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using hmono hs⟩
    have hfloor := (tendsto_floor_left_pure_ceil_sub_one (a t)).comp ht
    refine ⟨v (⌈a t⌉ - 1).toNat, ?_⟩
    simpa only [Function.comp_def, Int.floor_toNat] using
      (tendsto_pure_nhds (fun j : ℤ => v j.toNat) (⌈a t⌉ - 1)).comp hfloor

private theorem wordWalk_step (k : ℕ → ℕ) (i : ℕ) :
    wordWalk k (i + 1) = wordWalk k i + ((k i : ℤ) - 1) := by
  rw [wordWalk, wordWalk, Finset.sum_range_succ]

private theorem pathInf_self_wordPath (f : D 1 ℝ) (u : I) : pathInf f u u = f u := by
  simp [pathInf]

private def gridTime (n : ℕ) (hn : 0 < n) (i : Fin n) : I :=
  ⟨((i : ℝ) + 1) / (n : ℝ),
    div_nonneg (by positivity) (Nat.cast_nonneg n),
    (div_le_one (Nat.cast_pos.mpr hn)).2 (by
      exact_mod_cast (Nat.succ_le_of_lt i.isLt))⟩

private theorem gridTime_injective (n : ℕ) (hn : 0 < n) :
    Function.Injective (gridTime n hn) := by
  intro i j hij
  have h := congrArg Subtype.val hij
  change ((i : ℝ) + 1) / (n : ℝ) = ((j : ℝ) + 1) / (n : ℝ) at h
  have hnR : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  have he := (div_left_inj' hnR).mp h
  apply Fin.ext
  have he' : (i : ℝ) = (j : ℝ) := by linarith
  exact_mod_cast he'

private def gridEmbedding (n : ℕ) (hn : 0 < n) : Fin n ↪ I :=
  ⟨gridTime n hn, gridTime_injective n hn⟩

private theorem n_mul_gridTime (n : ℕ) (hn : 0 < n) (i : Fin n) :
    (n : ℝ) * (gridTime n hn i : ℝ) = ((i.val + 1 : ℕ) : ℝ) := by
  change (n : ℝ) * (((i : ℝ) + 1) / (n : ℝ)) = ((i.val + 1 : ℕ) : ℝ)
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  push_cast
  ring

private theorem floor_n_mul_gridTime (n : ℕ) (hn : 0 < n) (i : Fin n) :
    ⌊(n : ℝ) * (gridTime n hn i : ℝ)⌋₊ = i.val + 1 := by
  rw [n_mul_gridTime, Nat.floor_natCast]

private theorem leftLim_floor_step {n : ℕ} (hn : 0 < n) (v : ℕ → ℝ) {t : I} (ht : 0 < t) :
    Function.leftLim (fun s : I => v ⌊(n : ℝ) * (s : ℝ)⌋₊) t =
      v (⌈(n : ℝ) * (t : ℝ)⌉ - 1).toNat := by
  have hne : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  apply leftLim_eq_of_tendsto (h := hne)
  have hm : Tendsto (fun s : I => (n : ℝ) * (s : ℝ)) (𝓝[<] t)
      (𝓝[<] ((n : ℝ) * (t : ℝ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(continuous_const.mul continuous_subtype_val).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_lt_mul_of_pos_left hs (Nat.cast_pos.mpr hn)
  have hf := (tendsto_floor_left_pure_ceil_sub_one ((n : ℝ) * (t : ℝ))).comp hm
  have hlim := (tendsto_pure_nhds (fun z : ℤ => v z.toNat)
    (⌈(n : ℝ) * (t : ℝ)⌉ - 1)).comp hf
  simpa only [Function.comp_def, Int.floor_toNat] using hlim

theorem isCadlag_wordPath (n : ℕ) (r : ℝ) (k : ℕ → ℕ) :
    IsCadlag fun t : I => (wordWalk k ⌊(n : ℝ) * t⌋₊ : ℝ) / r := by
  exact isCadlag_floor_step_wordPath n fun j => (wordWalk k j : ℝ) / r

/-- The path on `[0,1]` that takes the value `W i / r` at the times `i / n`, constant in between, where
`W` is the walk with steps `k i - 1`. -/
def wordPath (n : ℕ) (r : ℝ) (k : ℕ → ℕ) : D 1 ℝ where
  toFun t := (wordWalk k ⌊(n : ℝ) * t⌋₊ : ℝ) / r
  isCadlag' := isCadlag_wordPath n r k

private theorem leftLim_wordPath_grid (n : ℕ) (hn : 0 < n) (r : ℝ) (k : ℕ → ℕ)
    (i : Fin n) :
    Function.leftLim (wordPath n r k) (gridTime n hn i) =
      (wordWalk k i.val : ℝ) / r := by
  let v : ℕ → ℝ := fun j => (wordWalk k j : ℝ) / r
  have hfun : (wordPath n r k : I → ℝ) = fun s : I => v ⌊(n : ℝ) * (s : ℝ)⌋₊ := rfl
  have hpos : 0 < (gridTime n hn i : ℝ) := by
    change 0 < ((i : ℝ) + 1) / (n : ℝ)
    exact div_pos (by positivity) (Nat.cast_pos.mpr hn)
  rw [hfun, leftLim_floor_step hn v hpos, n_mul_gridTime, Int.ceil_natCast]
  have hi : (((i.val + 1 : ℕ) : ℤ) - 1).toNat = i.val := by omega
  rw [hi]

private theorem wordPath_grid (n : ℕ) (hn : 0 < n) (r : ℝ) (k : ℕ → ℕ)
    (i : Fin n) :
    wordPath n r k (gridTime n hn i) = (wordWalk k (i.val + 1) : ℝ) / r := by
  change (wordWalk k ⌊(n : ℝ) * (gridTime n hn i : ℝ)⌋₊ : ℝ) / r = _
  rw [floor_n_mul_gridTime]

private theorem jump_wordPath_grid (n : ℕ) (hn : 0 < n) (r : ℝ) (k : ℕ → ℕ) (i : Fin n) :
    wordPath n r k (gridTime n hn i) - Function.leftLim (wordPath n r k) (gridTime n hn i) =
      ((k i.val : ℝ) - 1) / r := by
  have hsucc : (wordWalk k (i.val + 1) : ℝ) =
      (wordWalk k i.val : ℝ) + ((k i.val : ℝ) - 1) := by
    rw [wordWalk_step]
    push_cast
    ring
  rw [wordPath_grid, leftLim_wordPath_grid, hsucc, add_div, add_sub_cancel_left]

private theorem jump_wordPath_off_grid (n : ℕ) (hn : 0 < n) (r : ℝ) (k : ℕ → ℕ)
    (u : I) (hu : u ∉ Set.range (gridTime n hn)) :
    wordPath n r k u - Function.leftLim (wordPath n r k) u = 0 := by
  let v : ℕ → ℝ := fun j => (wordWalk k j : ℝ) / r
  have hfun : (wordPath n r k : I → ℝ) = fun s : I => v ⌊(n : ℝ) * (s : ℝ)⌋₊ := rfl
  by_cases hu0 : u = 0
  · subst u
    rw [hfun, leftLim_eq_of_isBot (f := fun s : I => v ⌊(n : ℝ) * (s : ℝ)⌋₊)
      (a := (0 : I)) (fun b : I => b.2.1)]
    simp
  · have hpos : 0 < (u : ℝ) := bot_lt_iff_ne_bot.mpr hu0
    have hz : (n : ℝ) * (u : ℝ) ∉ Set.range (fun z : ℤ => (z : ℝ)) := by
      rintro ⟨z, hz⟩
      change (z : ℝ) = (n : ℝ) * (u : ℝ) at hz
      have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      have hzpos : 0 < z := by
        have : 0 < (z : ℝ) := by
          rw [hz]
          exact mul_pos hnR (show 0 < (u : ℝ) from hpos)
        exact_mod_cast this
      have hzle : z ≤ (n : ℤ) := by
        have : (z : ℝ) ≤ (n : ℝ) := by
          rw [hz]
          calc (n : ℝ) * (u : ℝ) ≤ (n : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left u.2.2 hnR.le
            _ = (n : ℝ) := mul_one _
        exact_mod_cast this
      let i : Fin n := ⟨z.toNat - 1, by omega⟩
      apply hu
      refine ⟨i, Subtype.ext ?_⟩
      change ((i.val : ℝ) + 1) / (n : ℝ) = (u : ℝ)
      have hi : (i.val : ℤ) + 1 = z := by dsimp [i]; omega
      rw [show (i.val : ℝ) + 1 = (z : ℝ) by exact_mod_cast hi, hz]
      exact mul_div_cancel_left₀ _ hnR.ne'
    have hc := (Int.ceil_eq_floor_add_one_iff_notMem ((n : ℝ) * (u : ℝ))).mpr hz
    rw [hfun, leftLim_floor_step hn v hpos, hc]
    simp only [add_sub_cancel_right, Int.floor_toNat, sub_self]

private theorem jump_wordPath_zero (r : ℝ) (k : ℕ → ℕ) (u : I) :
    wordPath 0 r k u - Function.leftLim (wordPath 0 r k) u = 0 := by
  have hfun : (wordPath 0 r k : I → ℝ) = fun _ : I => (0 : ℝ) := by
    funext s
    simp [wordPath, wordWalk]
  have hlim : Function.leftLim (fun _ : I => (0 : ℝ)) u = 0 := by
    by_cases hu : u = 0
    · subst u
      exact leftLim_eq_of_isBot (f := fun _ : I => (0 : ℝ)) (fun b : I => b.2.1)
    · have hne : (𝓝[<] u).NeBot :=
        nhdsLT_neBot_of_exists_lt ⟨0, bot_lt_iff_ne_bot.mpr hu⟩
      exact leftLim_eq_of_tendsto (f := fun _ : I => (0 : ℝ)) (h := hne) tendsto_const_nhds
  rw [hfun, hlim]
  simp

theorem pathInf_wordPath (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ) {s t : I} (hst : s ≤ t) :
    pathInf (wordPath n r k) s t = (wordInf k ⌊(n : ℝ) * s⌋₊ ⌊(n : ℝ) * t⌋₊ : ℝ) / r := by
  let v : ℕ → ℝ := fun j => (wordWalk k j : ℝ) / r
  let a : ℕ := ⌊(n : ℝ) * (s : ℝ)⌋₊
  let b : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hab : a ≤ b := by
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
  have himg : wordPath n r k '' Icc s t =
      v '' ((insert b (Finset.Icc a b) : Finset ℕ) : Set ℕ) := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨⌊(n : ℝ) * (u : ℝ)⌋₊, ?_, rfl⟩
      have hsu : s ≤ u := hu.1
      have hut : u ≤ t := hu.2
      have haj : a ≤ ⌊(n : ℝ) * (u : ℝ)⌋₊ :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left hsu (Nat.cast_nonneg n))
      have hjb : ⌊(n : ℝ) * (u : ℝ)⌋₊ ≤ b :=
        Nat.floor_mono (mul_le_mul_of_nonneg_left hut (Nat.cast_nonneg n))
      exact Finset.mem_coe.mpr (Finset.mem_insert.mpr
        (Or.inr (Finset.mem_Icc.mpr ⟨haj, hjb⟩)))
    · rintro ⟨j, hj, rfl⟩
      have hj' : j = b ∨ a ≤ j ∧ j ≤ b := by
        simpa [Finset.mem_insert, Finset.mem_Icc] using (Finset.mem_coe.mp hj)
      by_cases hja : j = a
      · refine ⟨s, ⟨le_rfl, hst⟩, ?_⟩
        change (wordWalk k ⌊(n : ℝ) * (s : ℝ)⌋₊ : ℝ) / r = v j
        rw [hja]
      · have haj : a ≤ j := by
          rcases hj' with rfl | h
          · exact hab
          · exact h.1
        have hjb : j ≤ b := by
          rcases hj' with rfl | h
          · exact le_rfl
          · exact h.2
        have hlt : a < j := lt_of_le_of_ne haj (Ne.symm hja)
        have hn : 0 < n := by
          by_contra hn0
          have hn0' : n = 0 := Nat.eq_zero_of_not_pos hn0
          have hb0 : b = 0 := by
            change ⌊(n : ℝ) * (t : ℝ)⌋₊ = 0
            rw [hn0']
            simp
          omega
        have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
        let u : I := ⟨(j : ℝ) / (n : ℝ),
          div_nonneg (Nat.cast_nonneg j) hnR.le,
          (div_le_one hnR).2 (by
            have hb_le : (b : ℝ) ≤ (n : ℝ) * (t : ℝ) := by
              exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.2.1)
            have hj_le : (j : ℝ) ≤ (b : ℝ) := by exact_mod_cast hjb
            have ht_le : (n : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
              calc (n : ℝ) * (t : ℝ) ≤ (n : ℝ) * 1 :=
                    mul_le_mul_of_nonneg_left t.2.2 hnR.le
                _ = (n : ℝ) := mul_one _
            linarith)⟩
        refine ⟨u, ⟨?_, ?_⟩, ?_⟩
        · change (s : ℝ) ≤ (j : ℝ) / (n : ℝ)
          have hsx : (n : ℝ) * (s : ℝ) < (j : ℝ) :=
            (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) s.2.1)).mp
              (show ⌊(n : ℝ) * (s : ℝ)⌋₊ < j from hlt)
          have hsx' : (s : ℝ) * (n : ℝ) < (j : ℝ) := by
            simpa [mul_comm] using hsx
          exact (le_div_iff₀ hnR).2 hsx'.le
        · change (j : ℝ) / (n : ℝ) ≤ (t : ℝ)
          have hb_le : (b : ℝ) ≤ (n : ℝ) * (t : ℝ) :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) t.2.1)
          have hj_le : (j : ℝ) ≤ (b : ℝ) := by exact_mod_cast hjb
          have hjtn : (j : ℝ) ≤ (t : ℝ) * (n : ℝ) := by
            rw [mul_comm]
            linarith
          exact (div_le_iff₀ hnR).2 hjtn
        · change v ⌊(n : ℝ) * (u : ℝ)⌋₊ = v j
          have hnu : (n : ℝ) * (u : ℝ) = (j : ℝ) := by
            change (n : ℝ) * ((j : ℝ) / (n : ℝ)) = (j : ℝ)
            exact mul_div_cancel₀ _ hnR.ne'
          rw [hnu, Nat.floor_natCast]
  rw [pathInf, himg]
  have hS : (insert b (Finset.Icc a b) : Finset ℕ).Nonempty :=
    Finset.insert_nonempty _ _
  have hlow : ∀ y ∈ v '' ((insert b (Finset.Icc a b) : Finset ℕ) : Set ℕ),
      (wordInf k a b : ℝ) / r ≤ y := by
    rintro y ⟨j, hj, rfl⟩
    have hle : wordInf k a b ≤ wordWalk k j :=
      Finset.inf'_le (s := insert b (Finset.Icc a b)) (f := wordWalk k)
        (Finset.mem_coe.mp hj)
    have hle' : (wordInf k a b : ℝ) ≤ (wordWalk k j : ℝ) := by exact_mod_cast hle
    exact div_le_div_of_nonneg_right hle' hr.le
  have hmem : (wordInf k a b : ℝ) / r ∈
      v '' ((insert b (Finset.Icc a b) : Finset ℕ) : Set ℕ) := by
    obtain ⟨j, hj, hinf⟩ := Finset.exists_mem_eq_inf' (s := insert b (Finset.Icc a b))
      (H := hS) (f := wordWalk k)
    refine ⟨j, Finset.mem_coe.mpr hj, ?_⟩
    change v j = (((insert b (Finset.Icc a b)).inf' hS (wordWalk k) : ℤ) : ℝ) / r
    rw [hinf]
  apply le_antisymm
  · exact csInf_le ⟨_, hlow⟩ hmem
  · exact le_csInf ⟨_, hmem⟩ hlow

private theorem residual_wordPath_grid {n : ℕ} (hn : 0 < n) {r : ℝ} (hr : 0 < r)
    (k : ℕ → ℕ) (i : Fin n) (t : I) (hki : 1 < k i.val) :
    residual (wordPath n r k) (gridTime n hn i) t =
      (wordResidual k i.val ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r := by
  set b : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊ with hbdef
  by_cases htu : t < gridTime n hn i
  · have hb : b ≤ i.val := by
      have hx : (n : ℝ) * (t : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by
        have h1 : (n : ℝ) * (t : ℝ) < (n : ℝ) * (gridTime n hn i : ℝ) :=
          mul_lt_mul_of_pos_left htu (Nat.cast_pos.mpr hn)
        rwa [n_mul_gridTime] at h1
      have hlt : b < i.val + 1 := by
        rw [hbdef]
        exact (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) t.2.1)).mpr hx
      omega
    have hres : residual (wordPath n r k) (gridTime n hn i) t = 0 := by
      rw [residual, ite_eq_right (by
        rintro (hprec | heq)
        · exact (not_lt_of_ge htu.le) hprec.1
        · exact htu.ne heq.symm)]
    have hwres : wordResidual k i.val b = 0 := by
      rw [wordResidual, ite_eq_right (by omega)]
    rw [hres, hwres]
    simp
  · have hut : gridTime n hn i ≤ t := le_of_not_gt htu
    have hb : i.val < b := by
      have hle : i.val + 1 ≤ b := by
        rw [hbdef, ← floor_n_mul_gridTime n hn i]
        exact Nat.floor_mono (mul_le_mul_of_nonneg_left hut (Nat.cast_nonneg n))
      omega
    have hpath : pathInf (wordPath n r k) (gridTime n hn i) t -
        Function.leftLim (wordPath n r k) (gridTime n hn i) =
        ((wordInf k (i.val + 1) b - wordWalk k i.val : ℤ) : ℝ) / r := by
      rw [pathInf_wordPath n hr k hut, leftLim_wordPath_grid n hn r k i,
        floor_n_mul_gridTime n hn i]
      rw [show ⌊(n : ℝ) * (t : ℝ)⌋₊ = b from hbdef.symm]
      rw [← sub_div]
      congr 1
      push_cast
      ring
    by_cases hd : 0 ≤ wordInf k (i.val + 1) b - wordWalk k i.val
    · have hcond : Prec (wordPath n r k) (gridTime n hn i) t ∨
          gridTime n hn i = t := by
        by_cases heq : gridTime n hn i = t
        · exact Or.inr heq
        · left
          have hlt : gridTime n hn i < t := lt_of_le_of_ne hut heq
          have hnonneg :
              0 ≤ (((wordInf k (i.val + 1) b - wordWalk k i.val : ℤ) : ℝ)) / r :=
            div_nonneg (by exact_mod_cast hd) hr.le
          have hle : Function.leftLim (wordPath n r k) (gridTime n hn i) ≤
              pathInf (wordPath n r k) (gridTime n hn i) t := by
            linarith
          exact ⟨hlt, hle⟩
      have hres_eq : residual (wordPath n r k) (gridTime n hn i) t =
          (((wordInf k (i.val + 1) b - wordWalk k i.val : ℤ) : ℝ)) / r := by
        rw [residual, ite_eq_left hcond]
        exact hpath
      have hword_eq : (wordResidual k i.val b : ℝ) / r =
          (((wordInf k (i.val + 1) b - wordWalk k i.val : ℤ) : ℝ)) / r := by
        have hwr : wordResidual k i.val b =
            (wordInf k (i.val + 1) b - wordWalk k i.val).toNat := by
          rw [wordResidual, ite_eq_left hb]
        rw [hwr]
        congr 1
        rw [← Int.cast_natCast (R := ℝ), Int.toNat_of_nonneg hd]
      rw [hres_eq, hword_eq]
    · have hdneg : wordInf k (i.val + 1) b - wordWalk k i.val < 0 := lt_of_not_ge hd
      have hcond_false : ¬ (Prec (wordPath n r k) (gridTime n hn i) t ∨
          gridTime n hn i = t) := by
        rintro (hprec | heq)
        · have hneg :
              (((wordInf k (i.val + 1) b - wordWalk k i.val : ℤ) : ℝ)) / r < 0 :=
            div_neg_of_neg_of_pos (by exact_mod_cast hdneg) hr
          have hle : Function.leftLim (wordPath n r k) (gridTime n hn i) ≤
              pathInf (wordPath n r k) (gridTime n hn i) t := hprec.2
          linarith [hpath]
        · have hpath_u := hpath
          rw [← heq] at hpath_u
          rw [pathInf_self_wordPath] at hpath_u
          have hpos : 0 < ((k i.val : ℝ) - 1) / r := by
            have hkR : (1 : ℝ) < (k i.val : ℝ) := by exact_mod_cast hki
            exact div_pos (by linarith) hr
          have hneg :
              (((wordInf k (i.val + 1) b - wordWalk k i.val : ℤ) : ℝ)) / r < 0 :=
            div_neg_of_neg_of_pos (by exact_mod_cast hdneg) hr
          have hjump := jump_wordPath_grid n hn r k i
          have hjump_eq : ((k i.val : ℝ) - 1) / r =
              (((wordInf k (i.val + 1) b - wordWalk k i.val : ℤ) : ℝ)) / r := by
            rw [← hjump, hpath_u]
          linarith [hpos, hneg, hjump_eq]
      have hres : residual (wordPath n r k) (gridTime n hn i) t = 0 := by
        rw [residual, ite_eq_right hcond_false]
      have hwres : wordResidual k i.val b = 0 := by
        have hwr : wordResidual k i.val b =
            (wordInf k (i.val + 1) b - wordWalk k i.val).toNat := by
          rw [wordResidual, ite_eq_left hb]
        rw [hwr]
        exact Int.toNat_of_nonpos (le_of_lt hdneg)
      rw [hres, hwres]
      simp

/-- A sum over the jumps larger than `ε` of a function of the residuals at `s` and `t` and of the size of
the jump is the corresponding sum over the steps of the word. -/
theorem tsum_largeJumps_wordPath (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ) {ε : ℝ} (hε : 0 < ε)
    (F : ℝ × ℝ × ℝ → ℝ) (s t : I) :
    (∑' u : I, if ε < wordPath n r k u - Function.leftLim (wordPath n r k) u then
        F (residual (wordPath n r k) u s, residual (wordPath n r k) u t,
          wordPath n r k u - Function.leftLim (wordPath n r k) u) else 0) =
      ∑ i ∈ Finset.range n, if ε < ((k i : ℝ) - 1) / r then
        F ((wordResidual k i ⌊(n : ℝ) * s⌋₊ : ℝ) / r, (wordResidual k i ⌊(n : ℝ) * t⌋₊ : ℝ) / r,
          ((k i : ℝ) - 1) / r) else 0 := by
  classical
  by_cases hn0 : n = 0
  · subst n
    simp_rw [jump_wordPath_zero]
    simp [not_lt.mpr hε.le]
  · have hn : 0 < n := Nat.pos_of_ne_zero hn0
    rw [tsum_eq_sum (s := Finset.univ.map (gridEmbedding n hn))]
    · rw [Finset.sum_map]
      rw [← Fin.sum_univ_eq_sum_range (fun i =>
        if ε < ((k i : ℝ) - 1) / r then
          F ((wordResidual k i ⌊(n : ℝ) * s⌋₊ : ℝ) / r,
            (wordResidual k i ⌊(n : ℝ) * t⌋₊ : ℝ) / r,
            ((k i : ℝ) - 1) / r) else 0)]
      apply Finset.sum_congr rfl
      intro i _
      change (if ε < wordPath n r k (gridTime n hn i) -
            Function.leftLim (wordPath n r k) (gridTime n hn i) then
          F (residual (wordPath n r k) (gridTime n hn i) s,
            residual (wordPath n r k) (gridTime n hn i) t,
            wordPath n r k (gridTime n hn i) -
              Function.leftLim (wordPath n r k) (gridTime n hn i)) else 0) =
        (if ε < ((k i.val : ℝ) - 1) / r then
          F ((wordResidual k i.val ⌊(n : ℝ) * s⌋₊ : ℝ) / r,
            (wordResidual k i.val ⌊(n : ℝ) * t⌋₊ : ℝ) / r,
            ((k i.val : ℝ) - 1) / r) else 0)
      rw [jump_wordPath_grid n hn r k i]
      by_cases hcond : ε < ((k i.val : ℝ) - 1) / r
      · have hkiR : (1 : ℝ) < (k i.val : ℝ) := by
          have hpos : 0 < ((k i.val : ℝ) - 1) / r := lt_trans hε hcond
          have hmul : 0 < (k i.val : ℝ) - 1 := by
            have := mul_pos hpos hr
            rwa [div_mul_cancel₀ _ hr.ne'] at this
          linarith
        have hki : 1 < k i.val := by exact_mod_cast hkiR
        simp only [hcond, ite_true]
        rw [residual_wordPath_grid hn hr k i s hki,
          residual_wordPath_grid hn hr k i t hki]
      · simp only [hcond, ite_false]
    · intro u hu
      have hnot : u ∉ Set.range (gridTime n hn) := by
        intro hmem
        apply hu
        rcases hmem with ⟨i, hi⟩
        exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _,
          by simpa [gridEmbedding] using hi⟩
      rw [jump_wordPath_off_grid n hn r k u hnot]
      rw [ite_eq_right (not_lt.mpr hε.le)]

end LevyMaps
