module

public import LevyMaps.Statements.MapLimitDefinitions
public import LevyMaps.Proofs.Theorem21.GoodLabellings
public import LevyMaps.Proofs.Theorem12.LeafClock
public import LevyMaps.Proofs.Theorem12.WordModulus
public import LevyMaps.Proofs.Theorem12.RotatedPaths
public import Mathlib.Data.List.GetD
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Finset.Card

/-!
# The clock of the last visits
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

/-! ### Visits, arrival positions and zero counts -/

private def wordVisits (n : ℕ) (w : ℕ → ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun i => w i == 0

private def visitPos (n : ℕ) (w : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else (wordVisits n w).getD (i - 1) 0

private lemma wordVisits_pairwise_lt (n : ℕ) (w : ℕ → ℕ) :
    (wordVisits n w).Pairwise (· < ·) :=
  (List.pairwise_lt_range (n := n + 1)).filter (fun i => w i == 0)

private lemma mem_wordVisits {n : ℕ} {w : ℕ → ℕ} {i : ℕ} :
    i ∈ wordVisits n w ↔ i ≤ n ∧ w i = 0 := by
  simp [wordVisits, List.mem_filter, List.mem_range]

private lemma wordVisits_length (n : ℕ) (w : ℕ → ℕ) :
    (wordVisits n w).length = zeroCount w (n + 1) := by
  unfold wordVisits zeroCount
  have hnodup : ((List.range (n + 1)).filter fun i => w i == 0).Nodup :=
    (List.nodup_range (n := n + 1)).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  rw [List.toFinset_filter, List.toFinset_range]
  congr 1

private lemma zeroCount_succ (w : ℕ → ℕ) (b : ℕ) :
    zeroCount w (b + 1) = zeroCount w b + if w b = 0 then 1 else 0 := by
  unfold zeroCount
  have hrange : Finset.range (b + 1) = insert b (Finset.range b) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [hrange]
  by_cases hw : w b = 0
  · simp [Finset.filter_insert, hw, Finset.mem_range]
  · simp [Finset.filter_insert, hw]

private lemma zeroCount_mono (w : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    zeroCount w a ≤ zeroCount w b := by
  unfold zeroCount
  exact Finset.card_le_card
    (Finset.filter_subset_filter (fun i => w i = 0) (Finset.range_subset_range.mpr hab))

private lemma zeroCount_le (w : ℕ → ℕ) (b : ℕ) : zeroCount w b ≤ b := by
  unfold zeroCount
  calc ((Finset.range b).filter fun i => w i = 0).card ≤ (Finset.range b).card :=
        Finset.card_filter_le _ _
    _ = b := by simp

private lemma zeroCount_wordVisits_getElem {n : ℕ} (w : ℕ → ℕ) {a : ℕ}
    (ha : a < (wordVisits n w).length) :
    zeroCount w ((wordVisits n w)[a]) = a := by
  have hl : (wordVisits n w).Pairwise (· < ·) := wordVisits_pairwise_lt n w
  have hlen : 0 < (wordVisits n w).length := Nat.zero_lt_of_lt ha
  revert ha
  induction a with
  | zero =>
      intro ha
      unfold zeroCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i hi_in hi_zero
      simp only [Finset.mem_range] at hi_in
      have hle : (wordVisits n w)[0] ≤ n :=
        ((mem_wordVisits).mp (List.getElem_mem hlen)).1
      have hmem : i ∈ wordVisits n w :=
        mem_wordVisits.mpr ⟨le_trans (le_of_lt hi_in) hle, hi_zero⟩
      obtain ⟨b, hb_lt, hbl⟩ := List.mem_iff_getElem.mp hmem
      cases b with
      | zero => omega
      | succ b =>
          have hlt := hl.rel_getElem_of_lt hlen hb_lt (Nat.succ_pos b)
          rw [hbl] at hlt
          omega
  | succ a ih =>
      intro ha
      have ha' : a < (wordVisits n w).length := by omega
      have ih' := ih ha'
      have ha1 : a + 1 < (wordVisits n w).length := ha
      have hxy : (wordVisits n w)[a] < (wordVisits n w)[a + 1] :=
        hl.rel_getElem_of_lt ha' ha1 (Nat.lt_succ_self a)
      have hwx : w ((wordVisits n w)[a]) = 0 :=
        ((mem_wordVisits).mp (List.getElem_mem ha')).2
      have hset : (Finset.range ((wordVisits n w)[a + 1])).filter (fun i => w i = 0) =
          (Finset.range ((wordVisits n w)[a] + 1)).filter (fun i => w i = 0) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hiy, hiw⟩
          by_contra hnot
          have hge : (wordVisits n w)[a] + 1 ≤ i := by omega
          have hyN : (wordVisits n w)[a + 1] ≤ n :=
            ((mem_wordVisits).mp (List.getElem_mem ha1)).1
          have hiN : i ≤ n := by omega
          have hmem : i ∈ wordVisits n w := mem_wordVisits.mpr ⟨hiN, hiw⟩
          obtain ⟨b, hb_lt, hbl⟩ := List.mem_iff_getElem.mp hmem
          have hlab : (wordVisits n w)[a] < (wordVisits n w)[b] := by
            rw [hbl]
            omega
          have hlba1 : (wordVisits n w)[b] < (wordVisits n w)[a + 1] := by
            rw [hbl]
            exact hiy
          have hab : a < b := by
            by_contra hle
            have hb_le : b ≤ a := Nat.le_of_not_lt hle
            have hle' : (wordVisits n w)[b] ≤ (wordVisits n w)[a] := by
              rcases Nat.lt_or_eq_of_le hb_le with hlt | heq
              · exact (hl.rel_getElem_of_lt hb_lt ha' hlt).le
              · subst heq; exact le_rfl
            omega
          have hb_lt_a1 : b < a + 1 := by
            by_contra hge'
            have hge'' : a + 1 ≤ b := Nat.le_of_not_lt hge'
            have hle'' : (wordVisits n w)[a + 1] ≤ (wordVisits n w)[b] := by
              rcases Nat.lt_or_eq_of_le hge'' with hlt | heq
              · exact (hl.rel_getElem_of_lt ha1 hb_lt hlt).le
              · subst heq; exact le_rfl
            omega
          omega
        · rintro ⟨hi, hiw⟩
          exact ⟨by omega, hiw⟩
      calc
        zeroCount w ((wordVisits n w)[a + 1]) =
            ((Finset.range ((wordVisits n w)[a + 1])).filter fun i => w i = 0).card := rfl
        _ = ((Finset.range ((wordVisits n w)[a] + 1)).filter fun i => w i = 0).card := by rw [hset]
        _ = zeroCount w ((wordVisits n w)[a] + 1) := rfl
        _ = zeroCount w ((wordVisits n w)[a]) + 1 := by rw [zeroCount_succ, ite_eq_left hwx]
        _ = a + 1 := by rw [ih']

private lemma visitPos_zero (n : ℕ) (w : ℕ → ℕ) : visitPos n w 0 = 0 := by
  simp [visitPos]

private lemma visitPos_eq_getElem {n : ℕ} (w : ℕ → ℕ) {i : ℕ} (hi1 : 1 ≤ i)
    (hiK : i ≤ (wordVisits n w).length) :
    visitPos n w i = (wordVisits n w)[i - 1] := by
  have hlt : i - 1 < (wordVisits n w).length := by omega
  simp only [visitPos, Nat.ne_of_gt hi1, ↓reduceIte]
  exact List.getD_eq_getElem (l := wordVisits n w) (d := 0) hlt

private lemma visitPos_mem_wordVisits {n : ℕ} (w : ℕ → ℕ) {i : ℕ}
    (hi1 : 1 ≤ i) (hiK : i ≤ (wordVisits n w).length) :
    visitPos n w i ∈ wordVisits n w := by
  rw [visitPos_eq_getElem w hi1 hiK]
  exact List.mem_iff_getElem.mpr ⟨i - 1, by omega, rfl⟩

private lemma visitPos_le {n : ℕ} (w : ℕ → ℕ) {i : ℕ}
    (hiK : i ≤ (wordVisits n w).length) :
    visitPos n w i ≤ n + 1 := by
  by_cases hi0 : i = 0
  · simp [hi0, visitPos]
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hmem := visitPos_mem_wordVisits w hi1 hiK
    have := (mem_wordVisits.mp hmem).1
    omega

private lemma visitPos_zeroCount {n : ℕ} (w : ℕ → ℕ) {i : ℕ}
    (hi1 : 1 ≤ i) (hiK : i ≤ (wordVisits n w).length) :
    zeroCount w (visitPos n w i) = i - 1 := by
  rw [visitPos_eq_getElem w hi1 hiK]
  exact zeroCount_wordVisits_getElem w (by omega)

private lemma visitPos_mono {n : ℕ} (w : ℕ → ℕ) {i j : ℕ}
    (hij : i ≤ j) (hjK : j ≤ (wordVisits n w).length) :
    visitPos n w i ≤ visitPos n w j := by
  by_cases hi0 : i = 0
  · simp [hi0, visitPos]
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    have hj1 : 1 ≤ j := le_trans hi1 hij
    have hiK : i ≤ (wordVisits n w).length := le_trans hij hjK
    by_contra hnot
    have hyltx : visitPos n w j < visitPos n w i := lt_of_not_ge hnot
    have hxmem := visitPos_mem_wordVisits w hi1 hiK
    have hymem := visitPos_mem_wordVisits w hj1 hjK
    have hxzc := visitPos_zeroCount w hi1 hiK
    have hyzc := visitPos_zeroCount w hj1 hjK
    have hwy : w (visitPos n w j) = 0 := (mem_wordVisits.mp hymem).2
    have hsucc : zeroCount w (visitPos n w j + 1) = zeroCount w (visitPos n w j) + 1 := by
      rw [zeroCount_succ, ite_eq_left hwy]
    have hmono : zeroCount w (visitPos n w j + 1) ≤ zeroCount w (visitPos n w i) :=
      zeroCount_mono w (by omega)
    omega

private lemma nat_max_sub_min_eq_abs (a b : ℕ) :
    ((max a b : ℕ) : ℝ) - ((min a b : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  by_cases hab : a ≤ b
  · rw [max_eq_right hab, min_eq_left hab, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))]
  · have hba : b ≤ a := le_of_not_ge hab
    rw [max_eq_left hba, min_eq_right hba,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))]

private lemma floor_mul_unitInterval_le (n : ℕ) (s : I) :
    ⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ ≤ n + 1 := by
  have hnonneg : 0 ≤ ((n + 1 : ℕ) : ℝ) * (s : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) s.2.1
  have hle : ((n + 1 : ℕ) : ℝ) * (s : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg (n + 1) : (0 : ℝ) ≤ _)
  have hR : (⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ ((n + 1 : ℕ) : ℝ) :=
    (Nat.floor_le hnonneg).trans hle
  exact_mod_cast hR

private lemma visitPos_close_floor {n : ℕ} (w : ℕ → ℕ)
    (hKpos : 0 < (wordVisits n w).length)
    {γ δ : ℝ}
    (hδbound : γ + 3 / ((wordVisits n w).length : ℝ) ≤ δ)
    (hclock : ∀ b ≤ n + 1,
      |(zeroCount w b : ℝ) / ((wordVisits n w).length : ℝ) -
        (b : ℝ) / ((n + 1 : ℕ) : ℝ)| ≤ γ)
    (s : I) {i : ℕ} (hiK : i ≤ (wordVisits n w).length)
    (hsi : |((wordVisits n w).length : ℝ) * (s : ℝ) - (i : ℝ)| < 1) :
    |(visitPos n w i : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ)| ≤
      δ * ((n + 1 : ℕ) : ℝ) := by
  let K : ℕ := (wordVisits n w).length
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
  have hKleN : K ≤ n + 1 := by
    rw [show K = zeroCount w (n + 1) from wordVisits_length n w]
    exact zeroCount_le w (n + 1)
  have hKleNR : (K : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hKleN
  have hNpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hi_le : visitPos n w i ≤ n + 1 := visitPos_le w hiK
  have hzi : |(zeroCount w (visitPos n w i) : ℝ) - (i : ℝ)| ≤ 1 := by
    by_cases hi0 : i = 0
    · subst hi0
      simp [visitPos_zero, zeroCount]
    · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hzc := visitPos_zeroCount w hi1 hiK
      rw [hzc]
      have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by
        rw [Nat.cast_sub hi1]
        norm_num
      rw [hcast]
      norm_num
  have hclock_pos := hclock (visitPos n w i) hi_le
  have hdiv : |(visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ) - (i : ℝ) / (K : ℝ)| ≤
      γ + 1 / (K : ℝ) := by
    have h1 : |(visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ) -
        (zeroCount w (visitPos n w i) : ℝ) / (K : ℝ)| ≤ γ := by
      have heq : (visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ) -
          (zeroCount w (visitPos n w i) : ℝ) / (K : ℝ) =
          -((zeroCount w (visitPos n w i) : ℝ) / (K : ℝ) -
            (visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ)) := by ring
      rw [heq, abs_neg]
      exact hclock_pos
    have h2 : |(zeroCount w (visitPos n w i) : ℝ) / (K : ℝ) - (i : ℝ) / (K : ℝ)| ≤
        1 / (K : ℝ) := by
      rw [← sub_div]
      have h := div_le_div_of_nonneg_right hzi hKposR.le
      simpa [abs_div, abs_of_pos hKposR] using h
    calc
      |(visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ) - (i : ℝ) / (K : ℝ)|
          = |((visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ) -
              (zeroCount w (visitPos n w i) : ℝ) / (K : ℝ)) +
              ((zeroCount w (visitPos n w i) : ℝ) / (K : ℝ) - (i : ℝ) / (K : ℝ))| := by ring_nf
      _ ≤ |(visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ) -
              (zeroCount w (visitPos n w i) : ℝ) / (K : ℝ)| +
            |(zeroCount w (visitPos n w i) : ℝ) / (K : ℝ) - (i : ℝ) / (K : ℝ)| :=
            abs_add_le _ _
      _ ≤ γ + 1 / (K : ℝ) := add_le_add h1 h2
  have hsi_le : |(i : ℝ) / (K : ℝ) - (s : ℝ)| ≤ 1 / (K : ℝ) := by
    have hsub : (i : ℝ) / (K : ℝ) - (s : ℝ) =
        ((i : ℝ) - (K : ℝ) * (s : ℝ)) / (K : ℝ) := by
      field_simp [hKposR.ne']
    rw [hsub, abs_div, abs_of_pos hKposR]
    have habs : |(i : ℝ) - (K : ℝ) * (s : ℝ)| < 1 := by
      rwa [abs_sub_comm]
    exact le_of_lt (div_lt_div_of_pos_right habs hKposR)
  have hnorm : |(visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ) - (s : ℝ)| ≤
      γ + 2 / (K : ℝ) := by
    calc
      |(visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ) - (s : ℝ)|
          ≤ |(visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ) - (i : ℝ) / (K : ℝ)| +
            |(i : ℝ) / (K : ℝ) - (s : ℝ)| := abs_sub_le _ _ _
      _ ≤ (γ + 1 / (K : ℝ)) + 1 / (K : ℝ) := add_le_add hdiv hsi_le
      _ = γ + 2 / (K : ℝ) := by ring
  have hpos_mul : |(visitPos n w i : ℝ) - ((n + 1 : ℕ) : ℝ) * (s : ℝ)| ≤
      ((n + 1 : ℕ) : ℝ) * (γ + 2 / (K : ℝ)) := by
    calc
      |(visitPos n w i : ℝ) - ((n + 1 : ℕ) : ℝ) * (s : ℝ)|
          = |((n + 1 : ℕ) : ℝ) *
              ((visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ) - (s : ℝ))| := by
            congr 1
            field_simp [hNpos.ne']
      _ = ((n + 1 : ℕ) : ℝ) *
            |(visitPos n w i : ℝ) / ((n + 1 : ℕ) : ℝ) - (s : ℝ)| := by
            rw [abs_mul, abs_of_pos hNpos]
      _ ≤ ((n + 1 : ℕ) : ℝ) * (γ + 2 / (K : ℝ)) :=
            mul_le_mul_of_nonneg_left hnorm hNpos.le
  have hfloor_le : (⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤
      ((n + 1 : ℕ) : ℝ) * (s : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) s.2.1)
  have hfloor_lt : ((n + 1 : ℕ) : ℝ) * (s : ℝ) <
      (⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one (((n + 1 : ℕ) : ℝ) * (s : ℝ))
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hfloor_abs : |((n + 1 : ℕ) : ℝ) * (s : ℝ) -
      (⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hfloor_le)]
    linarith [hfloor_lt]
  have hpos_floor : |(visitPos n w i : ℝ) -
      (⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ)| ≤
      ((n + 1 : ℕ) : ℝ) * (γ + 2 / (K : ℝ)) + 1 := by
    calc
      |(visitPos n w i : ℝ) - (⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ)|
          ≤ |(visitPos n w i : ℝ) - ((n + 1 : ℕ) : ℝ) * (s : ℝ)| +
            |((n + 1 : ℕ) : ℝ) * (s : ℝ) -
              (⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ : ℝ)| := abs_sub_le _ _ _
      _ ≤ ((n + 1 : ℕ) : ℝ) * (γ + 2 / (K : ℝ)) + 1 := add_le_add hpos_mul hfloor_abs
  have h1 : 1 ≤ ((n + 1 : ℕ) : ℝ) * (1 / (K : ℝ)) := by
    rw [mul_one_div]
    rw [le_div_iff₀ hKposR]
    simpa using hKleNR
  have h3 : ((n + 1 : ℕ) : ℝ) * (γ + 3 / (K : ℝ)) =
      ((n + 1 : ℕ) : ℝ) * (γ + 2 / (K : ℝ)) +
        ((n + 1 : ℕ) : ℝ) * (1 / (K : ℝ)) := by ring
  have hint : ((n + 1 : ℕ) : ℝ) * (γ + 2 / (K : ℝ)) + 1 ≤
      ((n + 1 : ℕ) : ℝ) * (γ + 3 / (K : ℝ)) := by
    rw [h3]
    linarith
  have hfinal : ((n + 1 : ℕ) : ℝ) * (γ + 2 / (K : ℝ)) + 1 ≤
      ((n + 1 : ℕ) : ℝ) * δ := by
    exact hint.trans (mul_le_mul_of_nonneg_left hδbound hNpos.le)
  have hcomm : ((n + 1 : ℕ) : ℝ) * δ = δ * ((n + 1 : ℕ) : ℝ) := by ring
  exact hpos_floor.trans (hfinal.trans hcomm.le)

/-! ### Paths, distances and transport to arranged rows -/

private lemma wordLoopDist_dist_sub_le (w : ℕ → ℕ) (a b c d : ℕ) :
    |wordLoopDist w (min a b) (max a b) - wordLoopDist w (min c d) (max c d)| ≤
      wordLoopDist w (min a c) (max a c) + wordLoopDist w (min b d) (max b d) := by
  let D : ℕ → ℕ → ℝ := fun x y => wordLoopDist w (min x y) (max x y)
  have htri : ∀ x y z : ℕ, D x z ≤ D x y + D y z := fun x y z => wordLoopDist_triangle w x y z
  have hsym : ∀ x y : ℕ, D x y = D y x := fun x y => by
    simp only [D, min_comm, max_comm]
  have h1 : D a b ≤ D a c + D c b := htri a c b
  have h2 : D c d ≤ D c a + D a d := htri c a d
  have h3 : D a d ≤ D a b + D b d := htri a b d
  have h4 : D c b ≤ D c d + D d b := htri c d b
  have hlow : -(D a c + D b d) ≤ D a b - D c d := by
    have hca : D c a = D a c := hsym c a
    have h2' : D c d ≤ D a c + D a b + D b d := by linarith [h2, h3, hca]
    linarith
  have hhigh : D a b - D c d ≤ D a c + D b d := by
    have hdb : D d b = D b d := hsym d b
    have h4' : D c b ≤ D c d + D b d := by linarith [h4, hdb]
    linarith [h1, h4']
  exact abs_le.mpr ⟨hlow, hhigh⟩

private lemma bridgeExcursionWord_comp {n : ℕ}
    (ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1))) :
    bridgeExcursionWord (fun i => ω.1 (ω.2 i)) = rotatedWord minIndex ω := by
  have hm : minIndex (fun i => ω.1 (ω.2 i)) 1 = minIndex ω.1 ω.2 := by
    simp [minIndex, Equiv.Perm.one_apply]
  funext i
  unfold bridgeExcursionWord rotatedWord rotatePerm arrangedWord
  by_cases hi : i < n + 1
  · simp [hi, hm, Equiv.Perm.mul_apply]
  · simp [hi]

private lemma measure_bridgeExcursionWord_eq {n : ℕ}
    (ν : Measure (Fin (n + 1) → ℕ)) [IsProbabilityMeasure ν]
    (hexch : ∀ p : Equiv.Perm (Fin (n + 1)), ν.map (fun x => x ∘ p) = ν)
    (S : Set (ℕ → ℕ)) :
    ν {x : Fin (n + 1) → ℕ | bridgeExcursionWord x ∈ S} =
      arrangedLaw ν
        {ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) |
          rotatedWord minIndex ω ∈ S} := by
  let g : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) → (Fin (n + 1) → ℕ) :=
    fun ω i => ω.1 (ω.2 i)
  have hg : Measurable g := measurable_of_countable g
  have hmap : (arrangedLaw ν).map g = ν := by
    simpa using map_arrangedLaw_of_exchangeable (ν := ⟨ν, inferInstance⟩) hexch
  calc
    ν {x : Fin (n + 1) → ℕ | bridgeExcursionWord x ∈ S}
        = ((arrangedLaw ν).map g) {x : Fin (n + 1) → ℕ | bridgeExcursionWord x ∈ S} := by
          rw [hmap]
    _ = (arrangedLaw ν) (g ⁻¹' {x : Fin (n + 1) → ℕ | bridgeExcursionWord x ∈ S}) := by
          rw [Measure.map_apply hg MeasurableSet.of_discrete]
    _ = arrangedLaw ν {ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) |
          rotatedWord minIndex ω ∈ S} := by
          apply congrArg (arrangedLaw ν)
          ext ω
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          rw [show bridgeExcursionWord (g ω) = rotatedWord minIndex ω from by
            simpa [g] using bridgeExcursionWord_comp ω]

private lemma arrangedLaw_bridgePath_map {n : ℕ}
    (ν : Measure (Fin (n + 1) → ℕ)) [IsProbabilityMeasure ν]
    (hexch : ∀ p : Equiv.Perm (Fin (n + 1)), ν.map (fun x => x ∘ p) = ν)
    (r : ℝ) :
    (arrangedLaw ν).map
      (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
        bridgePath n r fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) =
    ν.map (fun x : Fin (n + 1) → ℕ => bridgePath n r fun i => (x i : ℤ) - 1) := by
  let g : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) → (Fin (n + 1) → ℕ) :=
    fun ω i => ω.1 (ω.2 i)
  have hg : Measurable g := measurable_of_countable g
  let F : (Fin (n + 1) → ℕ) → D 1 ℝ :=
    fun x => bridgePath n r fun i => (x i : ℤ) - 1
  have hF : Measurable F := measurable_of_countable F
  have hcomp : (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
        bridgePath n r fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1) = F ∘ g := by
    funext ω
    simp only [F, Function.comp_def]
    congr 1
    funext i
    simp [g, arrangedWord, i.isLt]
  calc
    (arrangedLaw ν).map
        (fun ω : (Fin (n + 1) → ℕ) × Equiv.Perm (Fin (n + 1)) =>
          bridgePath n r fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)
        = (arrangedLaw ν).map (F ∘ g) := by rw [hcomp]
    _ = ((arrangedLaw ν).map g).map F := (Measure.map_map hF hg).symm
    _ = ν.map F := by
          rw [show (arrangedLaw ν).map g = ν from by
            simpa using map_arrangedLaw_of_exchangeable (ν := ⟨ν, inferInstance⟩) hexch]

private lemma tendstoInDistribution_arrangedBridgePath
    {N : ℕ → ℕ} {r : ℕ → ℝ}
    {ν : ∀ j, ProbabilityMeasure (Fin (N j + 1) → ℕ)}
    {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) =
        (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) Q) :
    TendstoInDistribution
      (fun j (ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) =>
        bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1)
      atTop id (fun j => arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))) Q := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    exact (measurable_of_countable _).aemeasurable
  · exact aemeasurable_id
  · have hseq : (fun j : ℕ =>
        (⟨(arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))).map
          (fun ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) =>
            bridgePath (N j) (r j) fun i => (arrangedWord ω.1 ω.2 i : ℤ) - 1),
          inferInstance⟩ : ProbabilityMeasure (D 1 ℝ))) =
      (fun j : ℕ =>
        (⟨(ν j : Measure (Fin (N j + 1) → ℕ)).map
          (fun x : Fin (N j + 1) → ℕ =>
            bridgePath (N j) (r j) fun i => (x i : ℤ) - 1),
          inferInstance⟩ : ProbabilityMeasure (D 1 ℝ))) := by
      funext j
      apply Subtype.ext
      exact arrangedLaw_bridgePath_map (ν j : Measure (Fin (N j + 1) → ℕ)) (hexch j) (r j)
    rw [hseq]
    exact hB.tendsto

private lemma bridgeLaw_ae_exists_ne_zero (_hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∃ t : I, f t ≠ 0 := by
  let a : ℝ≥0 := 1 / 2
  have ha_coe : (a : ℝ) = 1 / 2 := by norm_num [a]
  have ha_lt : (a : ℝ) < 1 := by rw [ha_coe]; norm_num
  have ha_pos : (0 : ℝ≥0) < a := by
    change (0 : ℝ) < (a : ℝ)
    rw [ha_coe]; norm_num
  let R : D 1 ℝ → D (a : ℝ) ℝ := BGW.Skorokhod.restrict ha_lt.le
  let tA : Set.Icc (0 : ℝ) (a : ℝ) := ⟨(a : ℝ), a.2, le_rfl⟩
  let S : Set (D (a : ℝ) ℝ) := {g | g tA = 0}
  have hRmeas : Measurable R := BGW.Skorokhod.measurable_restrict ha_lt.le
  have hSmeas : MeasurableSet S :=
    (BGW.Skorokhod.measurable_eval tA) (measurableSet_singleton 0)
  have hQmap := hQ.prefix_law a ha_lt ha_pos
  let F : Ω → D (a : ℝ) ℝ := fun ω => DLoc.restrict a (X ω)
  have hFmeas : Measurable F := (DLoc.measurable_restrict a).comp hX.measurable
  have hpre : F ⁻¹' S = {ω | DLoc.eval a (X ω) = 0} := by
    ext ω
    change (DLoc.restrict a (X ω)) tA = 0 ↔ DLoc.eval a (X ω) = 0
    rfl
  have hPzero : P (F ⁻¹' S) = 0 := by
    rw [hpre]
    have hmap_eval := map_eval_eq_withDensity hX hint ha_pos
    have hmeas_eval : Measurable (fun ω => DLoc.eval a (X ω)) :=
      (DLoc.measurable_eval a).comp hX.measurable
    calc
      P {ω | DLoc.eval a (X ω) = 0} = (P.map (fun ω => DLoc.eval a (X ω))) {0} := by
        exact (Measure.map_apply hmeas_eval (measurableSet_singleton 0)).symm
      _ = (volume.withDensity fun x => ENNReal.ofReal (transitionDensity X P a x)) {0} := by
        rw [hmap_eval]
      _ = 0 := (withDensity_absolutelyContinuous volume _) (by simp)
  have hQpre : (Q : Measure (D 1 ℝ)) (R ⁻¹' S) = 0 := by
    calc
      (Q : Measure (D 1 ℝ)) (R ⁻¹' S) = ((Q : Measure (D 1 ℝ)).map R) S :=
        (Measure.map_apply hRmeas hSmeas).symm
      _ = (P.withDensity fun ω => ENNReal.ofReal
            (transitionDensity X P (1 - a) (-DLoc.eval a (X ω)) /
              transitionDensity X P 1 0)) (F ⁻¹' S) := by
            rw [hQmap]
            exact Measure.map_apply hFmeas hSmeas
      _ = 0 := (withDensity_absolutelyContinuous _ _) hPzero
  have hRpre : R ⁻¹' S = {f : D 1 ℝ | f ⟨(a : ℝ), a.2, ha_lt.le⟩ = 0} := by
    ext f
    simp [R, S, tA, BGW.Skorokhod.restrict]
  have hrestrict : (Q : Measure (D 1 ℝ))
      {f : D 1 ℝ | f ⟨(a : ℝ), a.2, ha_lt.le⟩ = 0} = 0 := by
    rw [← hRpre]
    exact hQpre
  filter_upwards [compl_mem_ae_iff.mpr hrestrict] with f hf
  refine ⟨⟨(a : ℝ), a.2, ha_lt.le⟩, ?_⟩
  simpa using hf

private lemma wordLooptreeMatrix_sub_wordCode_le {n : ℕ} (r : ℝ) (hr : 0 < r)
    (w : ℕ → ℕ) {ε γ δ : ℝ}
    (hKpos : 0 < (wordVisits n w).length)
    (hδbound : γ + 3 / ((wordVisits n w).length : ℝ) ≤ δ)
    (hclock : ∀ b ≤ n + 1,
      |(zeroCount w b : ℝ) / ((wordVisits n w).length : ℝ) -
        (b : ℝ) / ((n + 1 : ℕ) : ℝ)| ≤ γ)
    (hmod : ∀ s t : ℕ, s ≤ t → t ≤ n + 1 →
      (t : ℝ) - (s : ℝ) ≤ δ * ((n + 1 : ℕ) : ℝ) →
      wordLoopDist w s t ≤ (ε / 2) * r)
    (s t : I) :
    |wordLooptreeMatrix n r w (s, t) - wordCode (n + 1) r w 0 (s, t)| ≤ ε := by
  let K : ℕ := (wordVisits n w).length
  let N : ℝ := ((n + 1 : ℕ) : ℝ)
  have hrne : r ≠ 0 := ne_of_gt hr
  let x : ℕ → ℕ → ℝ := fun i l =>
    wordLoopDist w (visitPos n w (min i l)) (visitPos n w (max i l)) / r
  have hmatrix : wordLooptreeMatrix n r w (s, t) = gridMatrix K x (s, t) := by
    simp [wordLooptreeMatrix, wordVisits, visitPos, K, x]
  let c : ℕ := ⌊N * (s : ℝ)⌋₊
  let d : ℕ := ⌊N * (t : ℝ)⌋₊
  let y : ℝ := wordLoopDist w (min c d) (max c d) / r
  have hwordCode : wordCode (n + 1) r w 0 (s, t) = y := by
    simp only [wordCode, ↓reduceIte, y, c, d, N]
    by_cases hst : s ≤ t
    · have hmin : min s t = s := min_eq_left hst
      have hmax : max s t = t := max_eq_right hst
      have hfloor : ⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ ≤
          ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ := by
        apply Nat.floor_mono
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hst) (Nat.cast_nonneg _)
      rw [hmin, hmax, min_eq_left hfloor, max_eq_right hfloor]
    · have hts : t ≤ s := le_of_not_ge hst
      have hmin : min s t = t := min_eq_right hts
      have hmax : max s t = s := max_eq_left hts
      have hfloor : ⌊((n + 1 : ℕ) : ℝ) * (t : ℝ)⌋₊ ≤
          ⌊((n + 1 : ℕ) : ℝ) * (s : ℝ)⌋₊ := by
        apply Nat.floor_mono
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hts) (Nat.cast_nonneg _)
      rw [hmin, hmax, min_eq_right hfloor, max_eq_left hfloor]
  have hgrid : |gridMatrix K x (s, t) - y| ≤ ε := by
    apply abs_gridMatrix_sub_le hKpos x s t y
    intro i hiK l hlK hsi hsl
    let a : ℕ := visitPos n w i
    let b : ℕ := visitPos n w l
    have hpos_i : |(a : ℝ) - (c : ℝ)| ≤ δ * N :=
      visitPos_close_floor w hKpos hδbound hclock s hiK hsi
    have hpos_l : |(b : ℝ) - (d : ℝ)| ≤ δ * N :=
      visitPos_close_floor w hKpos hδbound hclock t hlK hsl
    have haN : a ≤ n + 1 := visitPos_le w hiK
    have hbN : b ≤ n + 1 := visitPos_le w hlK
    have hcN : c ≤ n + 1 := floor_mul_unitInterval_le n s
    have hdN : d ≤ n + 1 := floor_mul_unitInterval_le n t
    have hDac : wordLoopDist w (min a c) (max a c) ≤ (ε / 2) * r := by
      apply hmod (min a c) (max a c) min_le_max (max_le haN hcN)
      rw [nat_max_sub_min_eq_abs]
      exact hpos_i
    have hDbd : wordLoopDist w (min b d) (max b d) ≤ (ε / 2) * r := by
      apply hmod (min b d) (max b d) min_le_max (max_le hbN hdN)
      rw [nat_max_sub_min_eq_abs]
      exact hpos_l
    have hpos_min : visitPos n w (min i l) = min a b := by
      by_cases hil : i ≤ l
      · have hmono := visitPos_mono w hil hlK
        simp [a, b, min_eq_left hil, min_eq_left hmono]
      · have hli : l ≤ i := le_of_not_ge hil
        have hmono := visitPos_mono w hli hiK
        simp [a, b, min_eq_right hli, min_eq_right hmono]
    have hpos_max : visitPos n w (max i l) = max a b := by
      by_cases hil : i ≤ l
      · have hmono := visitPos_mono w hil hlK
        simp [a, b, max_eq_right hil, max_eq_right hmono]
      · have hli : l ≤ i := le_of_not_ge hil
        have hmono := visitPos_mono w hli hiK
        simp [a, b, max_eq_left hli, max_eq_left hmono]
    have hx_eq : x i l = wordLoopDist w (min a b) (max a b) / r := by
      simp [x, a, b, hpos_min, hpos_max]
    have hdist := wordLoopDist_dist_sub_le w a b c d
    have habs : |wordLoopDist w (min a b) (max a b) -
        wordLoopDist w (min c d) (max c d)| ≤ ε * r := by
      have hsum : |wordLoopDist w (min a b) (max a b) -
          wordLoopDist w (min c d) (max c d)| ≤ (ε / 2) * r + (ε / 2) * r :=
        hdist.trans (add_le_add hDac hDbd)
      have hring : (ε / 2) * r + (ε / 2) * r = ε * r := by ring
      linarith
    have hratio : |wordLoopDist w (min a b) (max a b) / r - y| ≤ ε := by
      have hdiv : wordLoopDist w (min a b) (max a b) / r - y =
          (wordLoopDist w (min a b) (max a b) -
            wordLoopDist w (min c d) (max c d)) / r := by
        simp only [y]
        ring
      rw [hdiv, abs_div, abs_of_pos hr]
      calc
        |wordLoopDist w (min a b) (max a b) - wordLoopDist w (min c d) (max c d)| / r
            ≤ (ε * r) / r := div_le_div_of_nonneg_right habs hr.le
        _ = ε := by field_simp [hrne]
    rw [hx_eq]
    exact hratio
  calc
    |wordLooptreeMatrix n r w (s, t) - wordCode (n + 1) r w 0 (s, t)|
        = |gridMatrix K x (s, t) - y| := by rw [hmatrix, hwordCode]
    _ ≤ ε := hgrid

private lemma rotatedPaths_convergence
    (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) =
        (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _)) :
    TendstoInDistribution
        (fun j (ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) =>
          arrangedPath (r j) ω) atTop (fun f => f)
        (fun j => arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure (D 1 ℝ)) ∧
      TendstoInDistribution
        (fun j (ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) =>
          wordPath (N j + 1) (r j) (rotatedWord minIndex ω)) atTop (fun f => f)
        (fun j => arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ)))
        ((Q : Measure (D 1 ℝ)).map vervaatD) := by
  have hsum' : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)),
      ∑ i, x i + 1 = N j + 1 := by
    intro j
    filter_upwards [hsum j] with x hx
    omega
  have hB_arr := tendstoInDistribution_arrangedBridgePath (N := N) (r := r)
    (ν := ν) (Q := (Q : Measure (D 1 ℝ))) hexch hB
  have hrot := IsBridgeLaw.tendstoInDistribution_rotatedPaths
    (N := N) (r := r) (ν := fun j => (ν j : Measure (Fin (N j + 1) → ℕ)))
    hT hX hint hQ hN hr hr' hsum' hB_arr
  exact ⟨hrot.1, hrot.2.2⟩

/-- The number of vertices of the looptree tends to infinity in probability. -/
theorem eventually_measure_visits_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _)) (K : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, (ν j : Measure (Fin (N j + 1) → ℕ))
      {x | zeroCount (bridgeExcursionWord x) (N j + 1) ≤ K} ≤ ENNReal.ofReal η := by
  have hrot := rotatedPaths_convergence hT hX hint hQ hN hexch hsum hr hr' hB
  have hQne : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∃ t : I, f t ≠ 0 :=
    bridgeLaw_ae_exists_ne_zero hT hX hint hQ
  have hsum' : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)),
      ∑ i, x i + 1 = N j + 1 := by
    intro j
    filter_upwards [hsum j] with x hx
    omega
  have hZ := eventually_measure_zeroCount_le (N := fun j => N j + 1) (r := r)
    (ν := fun j => (ν j : Measure (Fin (N j + 1) → ℕ)))
    hr' hsum' hQne hrot.1 (fun _ x p => minIndex x p) K
    (by norm_num : (0 : ℝ) < 1) hη
  filter_upwards [hZ] with j hj
  have htrans := measure_bridgeExcursionWord_eq (ν j : Measure (Fin (N j + 1) → ℕ))
    (hexch j) {w : ℕ → ℕ | zeroCount w (N j + 1) ≤ K}
  have htrans' : (ν j : Measure (Fin (N j + 1) → ℕ))
      {x | zeroCount (bridgeExcursionWord x) (N j + 1) ≤ K} =
      arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ))
        {ω | zeroCount (rotatedWord minIndex ω) (N j + 1) ≤ K} := by
    rw [show {x : Fin (N j + 1) → ℕ |
          zeroCount (bridgeExcursionWord x) (N j + 1) ≤ K} =
        {x : Fin (N j + 1) → ℕ |
          bridgeExcursionWord x ∈ {w : ℕ → ℕ | zeroCount w (N j + 1) ≤ K}} from by
          ext x; rfl]
    rw [show {ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) |
          zeroCount (rotatedWord minIndex ω) (N j + 1) ≤ K} =
        {ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) |
          rotatedWord minIndex ω ∈ {w : ℕ → ℕ | zeroCount w (N j + 1) ≤ K}} from by
          ext ω; rfl]
    exact htrans
  rw [htrans']
  refine (measure_mono ?_).trans hj
  intro ω hω
  exact Or.inl hω

/-- The distances interpolated along the last visits are uniformly close to the distances at the
proportional positions of the word. -/
theorem eventually_measure_wordLooptreeMatrix_sub_le (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ j in atTop, (ν j : Measure (Fin (N j + 1) → ℕ))
      {x | ∃ s t : I, ε < |wordLooptreeMatrix (N j) (r j) (bridgeExcursionWord x) (s, t) -
        wordCode (N j + 1) (r j) (bridgeExcursionWord x) 0 (s, t)|} ≤ ENNReal.ofReal η := by
  have hrot := rotatedPaths_convergence hT hX hint hQ hN hexch hsum hr hr' hB
  have hQne : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), ∃ t : I, f t ≠ 0 :=
    bridgeLaw_ae_exists_ne_zero hT hX hint hQ
  have hsum' : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)),
      ∑ i, x i + 1 = N j + 1 := by
    intro j
    filter_upwards [hsum j] with x hx
    omega
  have hN' : Tendsto (fun j => N j + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hN
  obtain ⟨δ, hδpos, hmod_ev⟩ := exists_eventually_measure_wordLoopDist_le
    (N := fun j => N j + 1) (r := r) (k := fun _ ω => rotatedWord minIndex ω)
    (Q := (Q : Measure (D 1 ℝ)).map vervaatD)
    hN' hr' hrot.2 (by positivity : 0 < ε / 2) (by positivity : 0 < η / 2)
  let γ : ℝ := δ / 2
  have hγpos : 0 < γ := half_pos hδpos
  let K0 : ℕ := max 2 (⌈6 / δ⌉₊ + 1)
  have hK0gt : 6 / δ < (K0 : ℝ) := by
    have hceil : 6 / δ ≤ (⌈6 / δ⌉₊ : ℝ) := Nat.le_ceil _
    have hnat : ⌈6 / δ⌉₊ < K0 := Nat.lt_of_succ_le (le_max_right _ _)
    have hlt : (⌈6 / δ⌉₊ : ℝ) < (K0 : ℝ) := by exact_mod_cast hnat
    linarith
  have hKδbound : ∀ {K : ℕ}, K0 < K → γ + 3 / (K : ℝ) ≤ δ := by
    intro K hKgt
    have hKposNat : 0 < K := lt_of_le_of_lt (Nat.zero_le K0) hKgt
    have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKposNat
    have hKgtR : 6 / δ < (K : ℝ) := lt_trans hK0gt (by exact_mod_cast hKgt)
    have h6 : 6 < (K : ℝ) * δ := by
      have := (div_lt_iff₀ hδpos).mp hKgtR
      linarith
    have h3 : 3 / (K : ℝ) < δ / 2 := by
      rw [div_lt_iff₀ hKpos]
      nlinarith
    dsimp [γ]
    linarith
  have hZ := eventually_measure_zeroCount_le (N := fun j => N j + 1) (r := r)
    (ν := fun j => (ν j : Measure (Fin (N j + 1) → ℕ)))
    hr' hsum' hQne hrot.1 (fun _ x p => minIndex x p) K0 hγpos
    (by positivity : 0 < η / 2)
  filter_upwards [hmod_ev, hZ] with j hmodj hZj
  let ZBad : Set ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) :=
    {ω | zeroCount (rotatedWord minIndex ω) (N j + 1) ≤ K0 ∨
      ∃ b ≤ N j + 1, γ < |(zeroCount (rotatedWord minIndex ω) b : ℝ) /
        zeroCount (rotatedWord minIndex ω) (N j + 1) -
        (b : ℝ) / ((N j + 1 : ℕ) : ℝ)|}
  let ModBad : Set ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) :=
    {ω | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j + 1 ∧
      (t : ℝ) - (s : ℝ) ≤ δ * ((N j + 1 : ℕ) : ℝ) ∧
      (ε / 2) * r j < wordLoopDist (rotatedWord minIndex ω) s t}
  let BadArr : Set ((Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1))) :=
    {ω | ∃ s t : I, ε < |wordLooptreeMatrix (N j) (r j) (rotatedWord minIndex ω) (s, t) -
      wordCode (N j + 1) (r j) (rotatedWord minIndex ω) 0 (s, t)|}
  have hZj' : arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ)) ZBad ≤
      ENNReal.ofReal (η / 2) := by
    simpa [ZBad] using hZj
  have hmodj' : arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ)) ModBad ≤
      ENNReal.ofReal (η / 2) := by
    simpa [ModBad] using hmodj
  have hsub : BadArr ⊆ ZBad ∪ ModBad := by
    intro ω hω
    rcases hω with ⟨s, t, hsbad⟩
    by_contra hnot
    have hnotZ : ω ∉ ZBad := fun h => hnot (Or.inl h)
    have hnotM : ω ∉ ModBad := fun h => hnot (Or.inr h)
    have hnotZ' : ¬ (zeroCount (rotatedWord minIndex ω) (N j + 1) ≤ K0 ∨
        ∃ b ≤ N j + 1, γ < |(zeroCount (rotatedWord minIndex ω) b : ℝ) /
          zeroCount (rotatedWord minIndex ω) (N j + 1) -
          (b : ℝ) / ((N j + 1 : ℕ) : ℝ)|) := by
      simpa [ZBad] using hnotZ
    have hnotM' : ¬ (∃ s t : ℕ, s ≤ t ∧ t ≤ N j + 1 ∧
        (t : ℝ) - (s : ℝ) ≤ δ * ((N j + 1 : ℕ) : ℝ) ∧
        (ε / 2) * r j < wordLoopDist (rotatedWord minIndex ω) s t) := by
      simpa [ModBad] using hnotM
    rcases not_or.mp hnotZ' with ⟨hnotK, hnotClock⟩
    have hKgt : K0 < zeroCount (rotatedWord minIndex ω) (N j + 1) :=
      lt_of_not_ge hnotK
    have hclock : ∀ b ≤ N j + 1,
        |(zeroCount (rotatedWord minIndex ω) b : ℝ) /
            zeroCount (rotatedWord minIndex ω) (N j + 1) -
          (b : ℝ) / ((N j + 1 : ℕ) : ℝ)| ≤ γ := by
      intro b hb
      by_contra hbad
      exact hnotClock ⟨b, hb, lt_of_not_ge hbad⟩
    let w : ℕ → ℕ := rotatedWord minIndex ω
    have hKz : (wordVisits (N j) w).length = zeroCount w (N j + 1) :=
      wordVisits_length (N j) w
    have hKgt' : K0 < (wordVisits (N j) w).length := by
      rw [hKz]
      simpa [w] using hKgt
    have hKpos : 0 < (wordVisits (N j) w).length :=
      lt_of_le_of_lt (by omega : 0 ≤ K0) hKgt'
    have hδbound : γ + 3 / ((wordVisits (N j) w).length : ℝ) ≤ δ := hKδbound hKgt'
    have hclockK : ∀ b ≤ N j + 1,
        |(zeroCount w b : ℝ) / ((wordVisits (N j) w).length : ℝ) -
          (b : ℝ) / ((N j + 1 : ℕ) : ℝ)| ≤ γ := by
      intro b hb
      simpa [w, hKz] using hclock b hb
    have hmodK : ∀ s' t' : ℕ, s' ≤ t' → t' ≤ N j + 1 →
        (t' : ℝ) - (s' : ℝ) ≤ δ * ((N j + 1 : ℕ) : ℝ) →
        wordLoopDist w s' t' ≤ (ε / 2) * r j := by
      intro s' t' hst htN hdiff
      by_contra hbad
      exact hnotM' ⟨s', t', hst, htN, hdiff, lt_of_not_ge hbad⟩
    have hclose := wordLooptreeMatrix_sub_wordCode_le (n := N j) (r := r j) (hr := hr j)
      (w := w) (ε := ε) (γ := γ) (δ := δ) hKpos hδbound hclockK hmodK s t
    exact (not_lt_of_ge hclose) hsbad
  have htrans := measure_bridgeExcursionWord_eq (ν j : Measure (Fin (N j + 1) → ℕ))
    (hexch j) {w : ℕ → ℕ | ∃ s t : I, ε < |wordLooptreeMatrix (N j) (r j) w (s, t) -
      wordCode (N j + 1) (r j) w 0 (s, t)|}
  have htrans' : (ν j : Measure (Fin (N j + 1) → ℕ))
      {x | ∃ s t : I, ε < |wordLooptreeMatrix (N j) (r j) (bridgeExcursionWord x) (s, t) -
        wordCode (N j + 1) (r j) (bridgeExcursionWord x) 0 (s, t)|} =
      arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ)) BadArr := by
    rw [show {x : Fin (N j + 1) → ℕ |
          ∃ s t : I, ε < |wordLooptreeMatrix (N j) (r j) (bridgeExcursionWord x) (s, t) -
            wordCode (N j + 1) (r j) (bridgeExcursionWord x) 0 (s, t)|} =
        {x : Fin (N j + 1) → ℕ |
          bridgeExcursionWord x ∈ {w : ℕ → ℕ |
            ∃ s t : I, ε < |wordLooptreeMatrix (N j) (r j) w (s, t) -
              wordCode (N j + 1) (r j) w 0 (s, t)|}} from by
          ext x; rfl]
    rw [show BadArr = {ω : (Fin (N j + 1) → ℕ) × Equiv.Perm (Fin (N j + 1)) |
          rotatedWord minIndex ω ∈ {w : ℕ → ℕ |
            ∃ s t : I, ε < |wordLooptreeMatrix (N j) (r j) w (s, t) -
              wordCode (N j + 1) (r j) w 0 (s, t)|}} from by
          ext ω; rfl]
    exact htrans
  calc
    (ν j : Measure (Fin (N j + 1) → ℕ))
        {x | ∃ s t : I, ε < |wordLooptreeMatrix (N j) (r j) (bridgeExcursionWord x) (s, t) -
          wordCode (N j + 1) (r j) (bridgeExcursionWord x) 0 (s, t)|}
        = arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ)) BadArr := htrans'
    _ ≤ arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ)) (ZBad ∪ ModBad) :=
          measure_mono hsub
    _ ≤ arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ)) ZBad +
          arrangedLaw (ν j : Measure (Fin (N j + 1) → ℕ)) ModBad :=
          measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hZj' hmodj'
    _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring

end LevyMaps
