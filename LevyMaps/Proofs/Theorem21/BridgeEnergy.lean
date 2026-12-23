module

public import LevyMaps.Proofs.Theorem21.SmallDegrees
public import LevyMaps.Proofs.Theorem12.RotatedPaths
public import LevyMaps.Proofs.Theorem12.BridgeLocal
public import LevyMaps.Proofs.Levy.MeshEnergy
public import LevyMaps.Proofs.Theorem21.BinnedEnergy
public import LevyMaps.Proofs.Theorem21.EnergyTight

/-!
# The energy of the small steps of a bridge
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


/-- The rescaled step `(x_i - 1) / r`. -/
private def rescaledStep {m : ℕ} (r : ℝ) (x : Fin m → ℕ) : Fin m → ℝ :=
  fun i => ((x i : ℝ) - 1) / r

/-- The rescaled step kept when its degree is at most `B`, and `0` otherwise. -/
private def smallStep {m : ℕ} (r : ℝ) (B : ℕ) (x : Fin m → ℕ) : Fin m → ℝ :=
  fun i => if x i ≤ B then rescaledStep r x i else 0

/-- The positions whose degree is strictly larger than `B`. -/
private def discardedPositions {m : ℕ} (B : ℕ) (x : Fin m → ℕ) : Finset (Fin m) :=
  Finset.univ.filter (fun i => B < x i)

private lemma sum_filter_lt_sub_fin {α : Type*} [AddCommGroup α] {m : ℕ}
    (a c : ℕ) (ha : a ≤ c) (g : Fin m → α) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < c), g i) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin m => (i : ℕ) < a), g i) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => a ≤ (i : ℕ) ∧ (i : ℕ) < c), g i := by
  let s : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (i : ℕ) < c)
  let t : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => (i : ℕ) < a)
  have hsub : t ⊆ s := by
    intro i hi
    simp only [t, s, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_of_lt_of_le hi ha
  have hsdiff : s \ t = Finset.univ.filter (fun i : Fin m =>
      a ≤ (i : ℕ) ∧ (i : ℕ) < c) := by
    ext i
    simp only [s, t, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hic, hnot⟩
      exact ⟨le_of_not_gt hnot, hic⟩
    · rintro ⟨hia, hic⟩
      exact ⟨hic, not_lt.mpr hia⟩
  have h := Finset.sum_sdiff (f := g) hsub
  rw [hsdiff] at h
  exact (eq_sub_iff_add_eq.mpr h).symm

private lemma bridgePath_eval_div (n b : ℕ) (hb : 0 < b) (r : ℝ)
    (z : Fin (n + 1) → ℤ) {q : ℝ} (hq0 : 0 ≤ q) (hqb : q ≤ b) :
    bridgePath n r z (Set.projIcc (0 : ℝ) 1 zero_le_one (q / b)) =
      ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
          (i : ℕ) < ⌊(n : ℝ) * (q / b)⌋₊), z i : ℤ) : ℝ) / r := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hmem : q / b ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one hbR]
      exact hqb
  rw [Set.projIcc_of_mem zero_le_one hmem]
  rfl

private lemma meshIncrement_bridgePath_eq_binIncrement {n b : ℕ} (hb : 0 < b)
    (r : ℝ) (x : Fin (n + 1) → ℕ) (j : Fin b) :
    meshIncrement b (bridgePath n r (fun i => (x i : ℤ) - 1)) j =
      binIncrement (rescaledStep r x) b j := by
  classical
  let a : ℕ := ⌊(n : ℝ) * ((j : ℝ) / b)⌋₊
  let c : ℕ := ⌊(n : ℝ) * (((j : ℝ) + 1) / b)⌋₊
  have hjle : (j : ℝ) ≤ b := by exact_mod_cast j.isLt.le
  have hsuccle : (j : ℝ) + 1 ≤ b := by exact_mod_cast j.isLt
  have h0 := bridgePath_eval_div n b hb r (fun i => (x i : ℤ) - 1)
    (q := (j : ℝ)) (Nat.cast_nonneg _) hjle
  have h1 := bridgePath_eval_div n b hb r (fun i => (x i : ℤ) - 1)
    (q := (j : ℝ) + 1) (by positivity) hsuccle
  have h1' : bridgePath n r (fun i => (x i : ℤ) - 1)
      (Set.projIcc (0 : ℝ) 1 zero_le_one (((j : ℝ) + 1) / b)) =
      ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
          (i : ℕ) < c), ((x i : ℤ) - 1 : ℤ) : ℤ) : ℝ) / r := by
    simpa only [c] using h1
  have h0' : bridgePath n r (fun i => (x i : ℤ) - 1)
      (Set.projIcc (0 : ℝ) 1 zero_le_one ((j : ℝ) / b)) =
      ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
          (i : ℕ) < a), ((x i : ℤ) - 1 : ℤ) : ℤ) : ℝ) / r := by
    simpa only [a] using h0
  unfold meshIncrement binIncrement
  rw [h1', h0', ← sub_div]
  have hmono : a ≤ c := by
    apply Nat.floor_mono
    have hb0 : (0 : ℝ) ≤ b := by positivity
    have hjR : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    rw [div_le_div_iff_of_pos_right (by exact_mod_cast hb)]
    linarith
  have hdiff := sum_filter_lt_sub_fin (m := n + 1) a c hmono
    (fun i : Fin (n + 1) => (x i : ℤ) - 1)
  have hdiffR : ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
        (i : ℕ) < c), ((x i : ℤ) - 1 : ℤ) : ℤ) : ℝ) -
      ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
        (i : ℕ) < a), ((x i : ℤ) - 1 : ℤ) : ℤ) : ℝ) =
      ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
        a ≤ (i : ℕ) ∧ (i : ℕ) < c), ((x i : ℤ) - 1 : ℤ) : ℤ) : ℝ) := by
    rw [← Int.cast_sub, hdiff, Int.cast_sum]
  have hcast : ((∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
        a ≤ (i : ℕ) ∧ (i : ℕ) < c), ((x i : ℤ) - 1 : ℤ) : ℤ) : ℝ) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) =>
        a ≤ (i : ℕ) ∧ (i : ℕ) < c), ((x i : ℝ) - 1) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    push_cast
    ring
  rw [hdiffR, hcast, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private lemma smallDegreeEnergy_div_sq_eq {m : ℕ} (B : ℕ) {r : ℝ} (hr : r ≠ 0)
    (x : Fin m → ℕ) :
    smallDegreeEnergy B x / r ^ 2 =
      (∑ i, (smallStep r B x i) ^ 2) + (∑ i, smallStep r B x i) / r := by
  unfold smallDegreeEnergy
  rw [Finset.sum_div]
  have hterm : ∀ i : Fin m,
      (if x i ≤ B then (x i : ℝ) * ((x i : ℝ) - 1) / r ^ 2 else 0) =
        (smallStep r B x i) ^ 2 + smallStep r B x i / r := by
    intro i
    unfold smallStep rescaledStep
    by_cases h : x i ≤ B
    · simp only [h, ite_true]
      field_simp [hr]
      ring
    · simp [h]
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin m => x i ≤ B),
      (x i : ℝ) * ((x i : ℝ) - 1) / r ^ 2) =
      ∑ i : Fin m, (if x i ≤ B then (x i : ℝ) * ((x i : ℝ) - 1) / r ^ 2 else 0) := by
    rw [Finset.sum_filter]
  rw [hsum]
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_div]

private lemma smallStep_apply_of_le {m : ℕ} (r : ℝ) (B : ℕ) (x : Fin m → ℕ)
    {i : Fin m} (h : x i ≤ B) :
    smallStep r B x i = ((x i : ℝ) - 1) / r := by
  simp [smallStep, rescaledStep, h]

private lemma smallStep_apply_of_gt {m : ℕ} (r : ℝ) (B : ℕ) (x : Fin m → ℕ)
    {i : Fin m} (h : B < x i) :
    smallStep r B x i = 0 := by
  have hnot : ¬ x i ≤ B := not_le.mpr h
  simp [smallStep, hnot]

private lemma smallStep_abs_le_of_eventually {m : ℕ} (r : ℝ) (B : ℕ)
    (x : Fin m → ℕ) {ε : ℝ} (hε : 0 < ε) (hr0 : 0 < r) (hr1 : 1 / r ≤ ε)
    (hBle : (B : ℝ) - 1 ≤ ε * r) :
    ∀ i, |smallStep r B x i| ≤ ε := by
  intro i
  by_cases hle : x i ≤ B
  · rw [smallStep_apply_of_le r B x hle]
    have hupper : ((x i : ℝ) - 1) / r ≤ ε := by
      have hxle : ((x i : ℝ) - 1) ≤ ε * r := by
        have hnat : (x i : ℝ) ≤ (B : ℝ) := by exact_mod_cast hle
        linarith
      exact (div_le_iff₀ hr0).mpr hxle
    have hlower : -ε ≤ ((x i : ℝ) - 1) / r := by
      have hx0 : (0 : ℝ) ≤ (x i : ℝ) := Nat.cast_nonneg _
      have hnum : -1 ≤ (x i : ℝ) - 1 := by linarith
      have hdiv : -1 / r ≤ ((x i : ℝ) - 1) / r :=
        div_le_div_of_nonneg_right hnum hr0.le
      have hneg : -1 / r = -(1 / r) := by ring
      linarith
    exact abs_le.mpr ⟨hlower, hupper⟩
  · rw [smallStep_apply_of_gt r B x (lt_of_not_ge hle)]
    simp [abs_zero, hε.le]

private lemma discarded_card_le {m : ℕ} (r : ℝ) (B : ℕ) (x : Fin m → ℕ)
    {ε C : ℝ} (hε : 0 < ε) (hB : (B : ℝ) > ε * r) (hr0 : 0 < r)
    (hE : ∑ i, (rescaledStep r x i) ^ 2 ≤ C) :
    (discardedPositions B x).card ≤ ⌈C / ε ^ 2⌉₊ := by
  classical
  let G := discardedPositions B x
  have hterm : ∀ i ∈ G, ε ≤ rescaledStep r x i := by
    intro i hi
    simp only [G, discardedPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold rescaledStep
    rw [le_div_iff₀ hr0]
    have hnat : (x i : ℕ) ≥ B + 1 := by omega
    have hnatR : (x i : ℝ) ≥ (B : ℝ) + 1 := by exact_mod_cast hnat
    have hB' : (B : ℝ) > ε * r := hB
    nlinarith
  have hsq : ((G.card : ℝ) * ε ^ 2) ≤ ∑ i ∈ G, (rescaledStep r x i) ^ 2 := by
    calc
      (G.card : ℝ) * ε ^ 2 = ∑ _i ∈ G, ε ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ G, (rescaledStep r x i) ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have h0 : ε ≤ rescaledStep r x i := hterm i hi
        nlinarith [sq_nonneg ε]
  have hsumG_le : ∑ i ∈ G, (rescaledStep r x i) ^ 2 ≤ C := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) ?_).trans hE
    intro i _ _
    exact sq_nonneg _
  have hcardR : (G.card : ℝ) ≤ C / ε ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hε)]
    exact hsq.trans hsumG_le
  have hceil : (G.card : ℝ) ≤ (⌈C / ε ^ 2⌉₊ : ℝ) := by
    exact hcardR.trans (Nat.le_ceil _)
  exact_mod_cast hceil

private lemma discarded_sum_le {m : ℕ} (r : ℝ) (B : ℕ) (x : Fin m → ℕ)
    {ε C : ℝ} (hε : 0 < ε) (hB : (B : ℝ) > ε * r) (hr0 : 0 < r)
    (hE : ∑ i, (rescaledStep r x i) ^ 2 ≤ C) :
    ∑ i ∈ discardedPositions B x, rescaledStep r x i ≤ C / ε := by
  classical
  let G := discardedPositions B x
  have hterm : ∀ i ∈ G, ε * rescaledStep r x i ≤ (rescaledStep r x i) ^ 2 := by
    intro i hi
    simp only [G, discardedPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hy : ε ≤ rescaledStep r x i := by
      unfold rescaledStep
      rw [le_div_iff₀ hr0]
      have hnat : (x i : ℕ) ≥ B + 1 := by omega
      have hnatR : (x i : ℝ) ≥ (B : ℝ) + 1 := by exact_mod_cast hnat
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hy (hε.le.trans hy)
    simpa [sq] using hmul
  have hsumG_le : ∑ i ∈ G, (rescaledStep r x i) ^ 2 ≤ C := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G) ?_).trans hE
    intro i _ _
    exact sq_nonneg _
  have hmul : ε * ∑ i ∈ G, rescaledStep r x i ≤ C := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hterm).trans hsumG_le
  exact (le_div_iff₀ hε).mpr (by simpa [mul_comm] using hmul)

private lemma smallStep_energy_le {m : ℕ} (r : ℝ) (B : ℕ) (x : Fin m → ℕ) :
    ∑ i, (smallStep r B x i) ^ 2 ≤ ∑ i, (rescaledStep r x i) ^ 2 := by
  apply Finset.sum_le_sum
  intro i _
  unfold smallStep
  split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

private lemma sum_smallStep_eq_total_sub_discarded {m : ℕ} (r : ℝ) (B : ℕ)
    (x : Fin m → ℕ) :
    ∑ i, smallStep r B x i =
      (∑ i, rescaledStep r x i) - ∑ i ∈ discardedPositions B x, rescaledStep r x i := by
  classical
  let G := discardedPositions B x
  have hsmall : ∑ i, smallStep r B x i =
      ∑ i : Fin m, if i ∈ G then 0 else rescaledStep r x i := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : B < x i
    · have hmem : i ∈ G := by simp [G, discardedPositions, h]
      have hle : ¬ x i ≤ B := not_le.mpr h
      simp [smallStep, hle, hmem]
    · have hnotmem : i ∉ G := by simp [G, discardedPositions, h]
      have hle : x i ≤ B := le_of_not_gt h
      simp [smallStep, rescaledStep, hle, hnotmem]
  rw [hsmall]
  have hsplit : (∑ i : Fin m, rescaledStep r x i) =
      (∑ i ∈ G, rescaledStep r x i) +
        ∑ i : Fin m, if i ∈ G then 0 else rescaledStep r x i := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin m)) (fun i : Fin m => i ∈ G) (fun i => rescaledStep r x i)
    simpa [Finset.sum_filter, G] using h.symm
  linarith

private lemma sum_rescaledStep_eq {m : ℕ} (r : ℝ) (x : Fin m → ℕ) :
    ∑ i, rescaledStep r x i = ((∑ i, x i : ℕ) : ℝ) / r - (m : ℝ) / r := by
  unfold rescaledStep
  calc
    (∑ i, ((x i : ℝ) - 1) / r) = (∑ i, ((x i : ℝ) - 1)) / r := by
      rw [Finset.sum_div]
    _ = ((∑ i, (x i : ℝ)) - (m : ℝ)) / r := by
      congr 1
      simp
    _ = ((∑ i, x i : ℕ) : ℝ) / r - (m : ℝ) / r := by
      push_cast
      ring

private lemma abs_sum_smallStep_le {m : ℕ} (r : ℝ) (B : ℕ) (x : Fin m → ℕ)
    {ε C : ℝ} (hε : 0 < ε) (hB : (B : ℝ) > ε * r) (hr0 : 0 < r) (hm : 1 ≤ m)
    (hE : ∑ i, (rescaledStep r x i) ^ 2 ≤ C)
    (hsumx : ∑ i, x i = m - 1) :
    |∑ i, smallStep r B x i| ≤ 1 / r + C / ε := by
  have hdisc : ∑ i ∈ discardedPositions B x, rescaledStep r x i ≤ C / ε :=
    discarded_sum_le r B x hε hB hr0 hE
  have htotal : ∑ i, rescaledStep r x i = -1 / r := by
    rw [sum_rescaledStep_eq]
    have hcast : (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm]
      ring
    have hsumR : ((∑ i, x i : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [hsumx, hcast]
    rw [hsumR]
    ring_nf
  rw [sum_smallStep_eq_total_sub_discarded, htotal]
  have hdisc0 : 0 ≤ ∑ i ∈ discardedPositions B x, rescaledStep r x i := by
    apply Finset.sum_nonneg
    intro i hi
    simp only [discardedPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    unfold rescaledStep
    rw [le_div_iff₀ hr0]
    have hnat : (x i : ℕ) ≥ B + 1 := by omega
    have hnatR : (x i : ℝ) ≥ (B : ℝ) + 1 := by exact_mod_cast hnat
    nlinarith
  calc
    |-1 / r - ∑ i ∈ discardedPositions B x, rescaledStep r x i|
        = 1 / r + ∑ i ∈ discardedPositions B x, rescaledStep r x i := by
          have : -1 / r - ∑ i ∈ discardedPositions B x, rescaledStep r x i =
              -(1 / r + ∑ i ∈ discardedPositions B x, rescaledStep r x i) := by ring
          rw [this, abs_neg]
          rw [abs_of_nonneg (by positivity)]
    _ ≤ 1 / r + C / ε := add_le_add (le_refl (1 / r)) hdisc

private lemma squareCutoff_eq_sq_of_abs_le {ε x : ℝ} (hε : 0 < ε) (hx : |x| ≤ ε) :
    squareCutoff ε x = x ^ 2 := by
  unfold squareCutoff
  have hdiv : |x| / ε ≤ 1 := by
    rw [div_le_one hε]
    exact hx
  have hmin : min 1 (2 - |x| / ε) = 1 := min_eq_left (by linarith)
  rw [hmin, max_eq_right (by norm_num), mul_one]

private lemma squareCutoff_nonneg' (ε x : ℝ) : 0 ≤ squareCutoff ε x := by
  unfold squareCutoff
  exact mul_nonneg (sq_nonneg x) (le_max_left _ _)

private lemma squareCutoff_le_sq' (ε x : ℝ) : squareCutoff ε x ≤ x ^ 2 := by
  unfold squareCutoff
  have hfac : max 0 (min 1 (2 - |x| / ε)) ≤ 1 :=
    max_le (by norm_num) (min_le_left _ _)
  calc
    x ^ 2 * max 0 (min 1 (2 - |x| / ε)) ≤ x ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left hfac (sq_nonneg x)
    _ = x ^ 2 := by ring

private lemma squareCutoff_le_four_sq' {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    squareCutoff ε x ≤ 4 * ε ^ 2 := by
  by_cases hx : |x| ≤ 2 * ε
  · have hx2 : x ^ 2 ≤ 4 * ε ^ 2 := by
      have h3 : |x| ^ 2 ≤ (2 * ε) ^ 2 := by nlinarith [abs_nonneg x]
      rw [sq_abs] at h3
      nlinarith
    exact (squareCutoff_le_sq' ε x).trans hx2
  · push Not at hx
    have hdiv : 2 < |x| / ε := by
      rw [lt_div_iff₀ hε]
      nlinarith
    have hfac : max 0 (min 1 (2 - |x| / ε)) = 0 := by
      have hmin : min 1 (2 - |x| / ε) = 2 - |x| / ε := min_eq_right (by linarith)
      rw [hmin, max_eq_left (by linarith)]
    rw [squareCutoff, hfac, mul_zero]
    positivity

private lemma continuous_squareCutoff' (ε : ℝ) : Continuous (squareCutoff ε) := by
  unfold squareCutoff
  fun_prop



private lemma leftLim_restrict_eq_general {U a : ℝ} (haU : a ≤ U) (f : D U ℝ)
    (t : Set.Icc (0 : ℝ) a) :
    Function.leftLim (BGW.Skorokhod.restrict haU f) t =
      Function.leftLim f ⟨t, t.2.1, t.2.2.trans haU⟩ := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot_t : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    have hbot_q : IsBot (⟨t, t.2.1, t.2.2.trans haU⟩ : Set.Icc (0 : ℝ) U) := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    rw [leftLim_eq_of_isBot hbot_t, leftLim_eq_of_isBot hbot_q]
    rfl
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    let z : Set.Icc (0 : ℝ) a := ⟨0, le_rfl, by linarith [t.2.1, t.2.2]⟩
    have hzt : z < t := by
      change (0 : ℝ) < (t : ℝ)
      exact htpos
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨z, hzt⟩
    apply leftLim_eq_of_tendsto
    let q : Set.Icc (0 : ℝ) U := ⟨t, t.2.1, t.2.2.trans haU⟩
    let inc : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) U := fun u =>
      ⟨(u : ℝ), u.2.1, u.2.2.trans haU⟩
    have hinc_cont : Continuous inc :=
      Continuous.subtype_mk continuous_subtype_val (fun u => ⟨u.2.1, u.2.2.trans haU⟩)
    have hinc_t : inc t = q := rfl
    have hmem : ∀ᶠ u in 𝓝[<] t, inc u < q := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact Subtype.coe_lt_coe.mpr hu
    have hbase : Tendsto inc (𝓝[<] t) (𝓝 (inc t)) :=
      hinc_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hinc_t] at hbase
    have hinc_tend : Tendsto inc (𝓝[<] t) (𝓝[<] q) :=
      tendsto_nhdsWithin_iff.mpr ⟨hbase, hmem⟩
    exact ((isCadlag f).tendsto_nhdsLT_leftLim q).comp hinc_tend

private lemma leftLim_DLoc_restrict_eq {U : ℝ≥0} (f : DLoc)
    (t : Set.Icc (0 : ℝ) (U : ℝ)) :
    Function.leftLim (DLoc.restrict U f) t =
      Function.leftLim (fun u : ℝ≥0 => DLoc.eval u f) ⟨t, t.2.1⟩ := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot_t : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    have hbot_q : IsBot (⟨t, t.2.1⟩ : ℝ≥0) := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2
    rw [leftLim_eq_of_isBot hbot_t]
    rw [leftLim_eq_of_isBot (f := fun u : ℝ≥0 => DLoc.eval u f) hbot_q]
    rfl
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    let z : Set.Icc (0 : ℝ) (U : ℝ) := ⟨0, le_rfl, by linarith [t.2.1, t.2.2]⟩
    have hzt : z < t := by
      change (0 : ℝ) < (t : ℝ)
      exact htpos
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨z, hzt⟩
    apply leftLim_eq_of_tendsto
    let q : ℝ≥0 := ⟨t, t.2.1⟩
    let inc : Set.Icc (0 : ℝ) (U : ℝ) → ℝ≥0 := fun u => ⟨u, u.2.1⟩
    have hinc_cont : Continuous inc :=
      Continuous.subtype_mk continuous_subtype_val (fun u => u.2.1)
    have hmem : ∀ᶠ u in 𝓝[<] t, inc u < q := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact Subtype.coe_lt_coe.mpr hu
    have hbase : Tendsto inc (𝓝[<] t) (𝓝 q) :=
      hinc_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hinc_tend : Tendsto inc (𝓝[<] t) (𝓝[<] q) :=
      tendsto_nhdsWithin_iff.mpr ⟨hbase, hmem⟩
    exact (f.2.tendsto_nhdsLT_leftLim q).comp hinc_tend

private lemma continuousAt_cadlag_of_leftLim_eq {T : ℝ} {f : D T ℝ}
    {t : Set.Icc (0 : ℝ) T} (h : Function.leftLim f t = f t) : ContinuousAt f t := by
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · change Tendsto f (𝓝[<] t) (𝓝 (f t))
    simpa [h] using (isCadlag f).tendsto_nhdsLT_leftLim t
  · exact (isCadlag f).isRightContinuous t

private lemma bridge_ae_leftLim_eq_eval
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (_hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) {t : Set.Icc (0 : ℝ) 1}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)), Function.leftLim f t = f t := by
  classical
  let c : ℝ≥0 := ⟨((t : ℝ) + 1) / 2, by linarith [t.2.1, ht0]⟩
  have hc0 : 0 < c := by
    change (0 : ℝ) < ((t : ℝ) + 1) / 2
    linarith
  have hc_lt1 : (c : ℝ) < 1 := by
    change ((t : ℝ) + 1) / 2 < 1
    linarith
  have htc_lt : (t : ℝ) < c := by
    change (t : ℝ) < ((t : ℝ) + 1) / 2
    linarith
  let tc : Set.Icc (0 : ℝ) (c : ℝ) := ⟨t, t.2.1, htc_lt.le⟩
  let S : Set (D (c : ℝ) ℝ) := {g | Function.leftLim g tc = g tc}
  have hSmeas : MeasurableSet S :=
    measurableSet_eq_fun (BGW.Skorokhod.measurable_leftLim_eval tc)
      (BGW.Skorokhod.measurable_eval tc)
  let Rc : Ω → D (c : ℝ) ℝ := fun ω => DLoc.restrict c (X ω)
  have hRcMeas : Measurable Rc := (DLoc.measurable_restrict c).comp hX.measurable
  have hPae : ∀ᵐ ω ∂P, Rc ω ∈ S := by
    let tNN : ℝ≥0 := ⟨(t : ℝ), t.2.1⟩
    have htNN : 0 < tNN := ht0
    filter_upwards [BridgeLocal.ae_leftLim_eq_eval_fixed hT hX htNN] with ω hω
    change Function.leftLim (DLoc.restrict c (X ω)) tc = DLoc.restrict c (X ω) tc
    rw [leftLim_DLoc_restrict_eq]
    exact hω
  let Rmap : Measure (D (c : ℝ) ℝ) :=
    (Q : Measure (D 1 ℝ)).map (BGW.Skorokhod.restrict hc_lt1.le)
  have hQc_ae : ∀ᵐ g : D (c : ℝ) ℝ ∂Rmap, g ∈ S := by
    have hlaw : Rmap = (P.withDensity (bridgeWeight X P c)).map Rc := by
      dsimp only [Rmap]
      rw [hQ.prefix_law c hc_lt1 hc0]
      rfl
    rw [hlaw]
    change ∀ᵐ g : D (c : ℝ) ℝ ∂Measure.map Rc (P.withDensity (bridgeWeight X P c)),
      Function.leftLim g tc = g tc
    rw [ae_map_iff hRcMeas.aemeasurable hSmeas]
    exact (withDensity_absolutelyContinuous P (bridgeWeight X P c)).ae_le hPae
  have hQrestrict : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      BGW.Skorokhod.restrict hc_lt1.le f ∈ S := by
    change ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      Function.leftLim (BGW.Skorokhod.restrict hc_lt1.le f) tc =
        BGW.Skorokhod.restrict hc_lt1.le f tc
    rw [← ae_map_iff (BGW.Skorokhod.measurable_restrict hc_lt1.le).aemeasurable hSmeas]
    exact hQc_ae
  filter_upwards [hQrestrict] with f hf
  have hleft := leftLim_restrict_eq_general hc_lt1.le f tc
  have hq_eq : (⟨tc, tc.2.1, tc.2.2.trans hc_lt1.le⟩ : Set.Icc (0 : ℝ) 1) = t :=
    Subtype.ext rfl
  change Function.leftLim (BGW.Skorokhod.restrict hc_lt1.le f) tc =
    BGW.Skorokhod.restrict hc_lt1.le f tc at hf
  rw [hleft, hq_eq] at hf
  exact hf

private lemma bridge_ae_continuousAt_eval
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) (t : Set.Icc (0 : ℝ) 1) :
    ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      ContinuousAt (fun g : D 1 ℝ => g t) f := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    exact Eventually.of_forall fun f =>
      continuousAt_eval (continuousAt_cadlag_of_leftLim_eq (leftLim_eq_of_isBot hbot))
  · by_cases ht1 : (t : ℝ) = 1
    · have htop : t = (⟨1, zero_le_one, le_rfl⟩ : Set.Icc (0 : ℝ) 1) := Subtype.ext ht1
      rw [htop]
      exact Eventually.of_forall fun f =>
        (lipschitzWith_one_eval_right (by norm_num : (0 : ℝ) ≤ 1)).continuous.continuousAt
    · have ht0' : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have ht1' : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
      filter_upwards [bridge_ae_leftLim_eq_eval hT hX hint hQ ht0' ht1'] with f hf
      exact continuousAt_eval (continuousAt_cadlag_of_leftLim_eq hf)

private lemma meshIncrement_continuousAt_of_eval
    {b : ℕ} {f : D 1 ℝ} (j : Fin b)
    (h0 : ContinuousAt (fun g : D 1 ℝ =>
      g (Set.projIcc (0 : ℝ) 1 zero_le_one ((j : ℝ) / b))) f)
    (h1 : ContinuousAt (fun g : D 1 ℝ =>
      g (Set.projIcc (0 : ℝ) 1 zero_le_one (((j : ℝ) + 1) / b))) f) :
    ContinuousAt (fun g : D 1 ℝ => meshIncrement b g j) f := by
  convert h1.sub h0 using 1
  ext g
  rfl

private lemma bridge_ae_continuousAt_meshEnergy
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) (ε : ℝ) (b : ℕ) :
    ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      ContinuousAt (fun g : D 1 ℝ => meshEnergy ε b g) f := by
  have hinc : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      ∀ j : Fin b, ContinuousAt (fun g : D 1 ℝ => meshIncrement b g j) f := by
    apply ae_all_iff.mpr
    intro j
    have h0 := bridge_ae_continuousAt_eval hT hX hint hQ
      (Set.projIcc (0 : ℝ) 1 zero_le_one ((j : ℝ) / b))
    have h1 := bridge_ae_continuousAt_eval hT hX hint hQ
      (Set.projIcc (0 : ℝ) 1 zero_le_one (((j : ℝ) + 1) / b))
    filter_upwards [h0, h1] with f hf0 hf1
    exact meshIncrement_continuousAt_of_eval j hf0 hf1
  filter_upwards [hinc] with f hf
  have hsum : ∀ s : Finset (Fin b), ContinuousAt (fun g : D 1 ℝ =>
      ∑ j ∈ s, squareCutoff ε (meshIncrement b g j)) f := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert a s ha ih =>
        have hterm : ContinuousAt (fun g : D 1 ℝ =>
            squareCutoff ε (meshIncrement b g a)) f :=
          (continuous_squareCutoff' ε).continuousAt.comp (hf a)
        convert hterm.add ih using 1
        ext g
        simp [Finset.sum_insert ha]
  simpa only [meshEnergy] using hsum Finset.univ

private lemma measurable_meshEnergy' (ε : ℝ) (b : ℕ) :
    Measurable (fun f : D 1 ℝ => meshEnergy ε b f) := by
  unfold meshEnergy
  refine Finset.measurable_sum Finset.univ fun i _ => ?_
  exact (continuous_squareCutoff' ε).measurable.comp
    ((measurable_pi_apply i).comp (measurable_meshIncrement b))



/-- The positions of `Fin (n + 1)` lying in the `j`-th of `b` consecutive bins of the first `n`
places. -/
private def binPositions {n : ℕ} (b : ℕ) (j : Fin b) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i : Fin (n + 1) =>
    ⌊(n : ℝ) * ((j : ℝ) / b)⌋₊ ≤ (i : ℕ) ∧
      (i : ℕ) < ⌊(n : ℝ) * (((j : ℝ) + 1) / b)⌋₊)

private lemma binIncrement_eq_sum_binPositions {n : ℕ} (y : Fin (n + 1) → ℝ) (b : ℕ)
    (j : Fin b) :
    binIncrement y b j = ∑ i ∈ binPositions b j, y i := rfl

/-- A bin meets the set `G` if it contains a position of `G`. -/
private def markedBin {n : ℕ} (b : ℕ) (G : Finset (Fin (n + 1))) (j : Fin b) : Prop :=
  ∃ i ∈ binPositions b j, i ∈ G

private lemma card_markedBins_le {n b : ℕ} (hb : 0 < b) (G : Finset (Fin (n + 1))) :
    (Finset.univ.filter (fun j : Fin b => markedBin b G j)).card ≤ G.card := by
  classical
  let M : Finset (Fin b) := Finset.univ.filter (fun j : Fin b => markedBin b G j)
  let pick : {j : Fin b // j ∈ M} → {i : Fin (n + 1) // i ∈ G} := by
    intro j
    have hj : markedBin b G j.1 := by
      have hmem : j.1 ∈ M := j.2
      dsimp only [M] at hmem
      exact (Finset.mem_filter.mp hmem).2
    let h := Classical.choose hj
    have hh := Classical.choose_spec hj
    exact ⟨h, hh.2⟩
  have hpick_inj : Function.Injective pick := by
    intro j1 j2 heq
    have hj1mem : markedBin b G j1.1 := by
      have hmem : j1.1 ∈ M := j1.2
      dsimp only [M] at hmem
      exact (Finset.mem_filter.mp hmem).2
    have hj2mem : markedBin b G j2.1 := by
      have hmem : j2.1 ∈ M := j2.2
      dsimp only [M] at hmem
      exact (Finset.mem_filter.mp hmem).2
    let w1 := Classical.choose hj1mem
    have hw1 := Classical.choose_spec hj1mem
    let w2 := Classical.choose hj2mem
    have hw2 := Classical.choose_spec hj2mem
    have hvals : w1 = w2 := by
      have := congrArg Subtype.val heq
      simpa [pick, w1, w2] using this
    have hw1m : w1 ∈ binPositions b j1.1 := hw1.1
    have hw2m : w2 ∈ binPositions b j2.1 := hw2.1
    simp only [binPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hw1m hw2m
    rw [hvals] at hw1m
    have hle_floor : ∀ a c : Fin b, a.val < c.val →
        ⌊(n : ℝ) * (((a : ℝ) + 1) / b)⌋₊ ≤ ⌊(n : ℝ) * ((c : ℝ) / b)⌋₊ := by
      intro a c hac
      apply Nat.floor_mono
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
      rw [div_le_div_iff_of_pos_right (by exact_mod_cast hb)]
      have hnat : (a : ℕ) + 1 ≤ (c : ℕ) := Nat.succ_le_of_lt hac
      have hreal : (a : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast hnat
      linarith
    have hval_eq : j1.1.val = j2.1.val := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hfl := hle_floor j1.1 j2.1 hlt
        linarith [hw1m.2, hw2m.1]
      · have hfl := hle_floor j2.1 j1.1 hgt
        linarith [hw2m.2, hw1m.1]
    have hj_eq : j1.1 = j2.1 := Fin.ext hval_eq
    exact Subtype.ext hj_eq
  have hcard := Fintype.card_le_of_injective pick hpick_inj
  have hGcard : Fintype.card {i : Fin (n + 1) // i ∈ G} = G.card :=
    Fintype.card_coe G
  have hcard' : Fintype.card {j : Fin b // markedBin b G j} ≤
      Fintype.card {i : Fin (n + 1) // i ∈ G} := by
    simpa [M] using hcard
  calc
    (Finset.univ.filter (fun j : Fin b => markedBin b G j)).card
        = Fintype.card {j : Fin b // markedBin b G j} :=
          (Fintype.card_subtype (fun j : Fin b => markedBin b G j)).symm
    _ ≤ Fintype.card {i : Fin (n + 1) // i ∈ G} := hcard'
    _ = G.card := hGcard

private lemma meshEnergy_bridgePath_eq {n b : ℕ} (hb : 0 < b) (cutoff r : ℝ)
    (x : Fin (n + 1) → ℕ) :
    meshEnergy cutoff b (bridgePath n r (fun i => (x i : ℤ) - 1)) =
      ∑ j : Fin b, squareCutoff cutoff (binIncrement (rescaledStep r x) b j) := by
  unfold meshEnergy
  apply Finset.sum_congr rfl
  intro j _
  rw [meshIncrement_bridgePath_eq_binIncrement hb]

private lemma binIncrement_congr_of_not_marked {n b : ℕ} (r : ℝ) (B : ℕ)
    (x : Fin (n + 1) → ℕ) (j : Fin b)
    (hnot : ¬ markedBin b (discardedPositions B x) j) :
    binIncrement (rescaledStep r x) b j = binIncrement (smallStep r B x) b j := by
  classical
  rw [binIncrement_eq_sum_binPositions, binIncrement_eq_sum_binPositions]
  apply Finset.sum_congr rfl
  intro i hi
  have hiG : i ∉ discardedPositions B x := by
    intro hmem
    exact hnot ⟨i, hi, hmem⟩
  have hle : x i ≤ B := by
    simp only [discardedPositions, Finset.mem_filter, Finset.mem_univ, true_and] at hiG
    exact le_of_not_gt hiG
  simp [smallStep, rescaledStep, hle]

private lemma meshEnergy_upper_bound {n b : ℕ} (hb : 0 < b) (r ρ δ₁ δ₂ : ℝ)
    (B : ℕ) (x : Fin (n + 1) → ℕ) (hρ : 0 < ρ)
    (hV : |(∑ j : Fin b, (binIncrement (smallStep r B x) b j) ^ 2) -
      ∑ i, (smallStep r B x i) ^ 2| ≤ δ₁)
    (hM : (∑ j ∈ Finset.univ.filter (fun j : Fin b =>
      markedBin b (discardedPositions B x) j),
        (binIncrement (smallStep r B x) b j) ^ 2) ≤ δ₂)
    (hL : ∀ j : Fin b, |binIncrement (smallStep r B x) b j| ≤ ρ) :
    (∑ i, (smallStep r B x i) ^ 2) ≤
      meshEnergy ρ b (bridgePath n r (fun i => (x i : ℤ) - 1)) + δ₁ + δ₂ := by
  classical
  let G := discardedPositions B x
  let M : Finset (Fin b) := Finset.univ.filter (fun j : Fin b => markedBin b G j)
  let Δ : Fin b → ℝ := fun j => binIncrement (rescaledStep r x) b j
  let Δh : Fin b → ℝ := fun j => binIncrement (smallStep r B x) b j
  have hmesh : meshEnergy ρ b (bridgePath n r (fun i => (x i : ℤ) - 1)) =
      ∑ j : Fin b, squareCutoff ρ (Δ j) := by
    rw [meshEnergy_bridgePath_eq hb]
  have hnonM_eq : ∀ j : Fin b, j ∉ M → squareCutoff ρ (Δ j) = (Δh j) ^ 2 := by
    intro j hj
    have hnot : ¬ markedBin b G j := by simpa [M] using hj
    have hΔ : Δ j = Δh j := binIncrement_congr_of_not_marked r B x j hnot
    have hΔabs : |Δ j| ≤ ρ := by
      rw [hΔ]
      exact hL j
    rw [squareCutoff_eq_sq_of_abs_le hρ hΔabs, hΔ]
  have hsum_nonM_cut : (∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M),
      squareCutoff ρ (Δ j)) = ∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M),
        (Δh j) ^ 2 := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjnot : j ∉ M := by simpa using hj
    exact hnonM_eq j hjnot
  have hsum_nonM_le_mesh : (∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M),
        squareCutoff ρ (Δ j)) ≤ ∑ j : Fin b, squareCutoff ρ (Δ j) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_univ j
    · intro j _ _
      exact squareCutoff_nonneg' ρ (Δ j)
  have hsplit : (∑ j : Fin b, (Δh j) ^ 2) =
      (∑ j ∈ M, (Δh j) ^ 2) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M), (Δh j) ^ 2 := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin b)) (fun j : Fin b => j ∈ M) (fun j => (Δh j) ^ 2)
    simpa [Finset.sum_filter, M] using h.symm
  have hV' : |(∑ j : Fin b, (Δh j) ^ 2) - ∑ i, (smallStep r B x i) ^ 2| ≤ δ₁ := by
    simpa [Δh] using hV
  have hE_le_V : (∑ i, (smallStep r B x i) ^ 2) ≤ (∑ j : Fin b, (Δh j) ^ 2) + δ₁ := by
    have h := (abs_le.mp hV').1
    linarith
  have hV_le : (∑ j : Fin b, (Δh j) ^ 2) ≤
      meshEnergy ρ b (bridgePath n r (fun i => (x i : ℤ) - 1)) + δ₂ := by
    have hM' : (∑ j ∈ M, (Δh j) ^ 2) ≤ δ₂ := by simpa [M, Δh, G] using hM
    have hnonM_le_mesh : (∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M),
          (Δh j) ^ 2) ≤ meshEnergy ρ b (bridgePath n r (fun i => (x i : ℤ) - 1)) := by
      calc
        (∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M), (Δh j) ^ 2)
            = ∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M),
                squareCutoff ρ (Δ j) := hsum_nonM_cut.symm
        _ ≤ ∑ j : Fin b, squareCutoff ρ (Δ j) := hsum_nonM_le_mesh
        _ = meshEnergy ρ b (bridgePath n r (fun i => (x i : ℤ) - 1)) := hmesh.symm
    calc
      (∑ j : Fin b, (Δh j) ^ 2) = (∑ j ∈ M, (Δh j) ^ 2) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M), (Δh j) ^ 2 := hsplit
      _ ≤ δ₂ + meshEnergy ρ b (bridgePath n r (fun i => (x i : ℤ) - 1)) :=
          add_le_add hM' hnonM_le_mesh
      _ = meshEnergy ρ b (bridgePath n r (fun i => (x i : ℤ) - 1)) + δ₂ := by ring
  linarith

private lemma meshEnergy_lower_bound {n b : ℕ} (hb : 0 < b) (r cutoff δ₃ : ℝ)
    (B N : ℕ) (x : Fin (n + 1) → ℕ) (hcut : 0 < cutoff)
    (hGcard : (discardedPositions B x).card ≤ N)
    (hfour : (N : ℝ) * (4 * cutoff ^ 2) ≤ δ₃) :
    meshEnergy cutoff b (bridgePath n r (fun i => (x i : ℤ) - 1)) ≤
      (∑ j : Fin b, (binIncrement (smallStep r B x) b j) ^ 2) + δ₃ := by
  classical
  let G := discardedPositions B x
  let M : Finset (Fin b) := Finset.univ.filter (fun j : Fin b => markedBin b G j)
  let Δ : Fin b → ℝ := fun j => binIncrement (rescaledStep r x) b j
  let Δh : Fin b → ℝ := fun j => binIncrement (smallStep r B x) b j
  have hmesh : meshEnergy cutoff b (bridgePath n r (fun i => (x i : ℤ) - 1)) =
      ∑ j : Fin b, squareCutoff cutoff (Δ j) := by
    rw [meshEnergy_bridgePath_eq hb]
  have hsplitCut : (∑ j : Fin b, squareCutoff cutoff (Δ j)) =
      (∑ j ∈ M, squareCutoff cutoff (Δ j)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M),
          squareCutoff cutoff (Δ j) := by
    have h := Finset.sum_filter_add_sum_filter_not
      (Finset.univ : Finset (Fin b)) (fun j : Fin b => j ∈ M)
      (fun j => squareCutoff cutoff (Δ j))
    simpa [Finset.sum_filter, M] using h.symm
  have hnonM : (∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M),
        squareCutoff cutoff (Δ j)) ≤
      ∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M), (Δh j) ^ 2 := by
    apply Finset.sum_le_sum
    intro j hj
    have hjnot : j ∉ M := by simpa using hj
    have hnot : ¬ markedBin b G j := by simpa [M] using hjnot
    have hΔ : Δ j = Δh j := binIncrement_congr_of_not_marked r B x j hnot
    calc
      squareCutoff cutoff (Δ j) = squareCutoff cutoff (Δh j) := by rw [hΔ]
      _ ≤ (Δh j) ^ 2 := squareCutoff_le_sq' cutoff (Δh j)
  have hnonM_le_V : (∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M),
        (Δh j) ^ 2) ≤ ∑ j : Fin b, (Δh j) ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_univ j
    · intro j _ _
      exact sq_nonneg _
  have hmarked_le : (∑ j ∈ M, squareCutoff cutoff (Δ j)) ≤ δ₃ := by
    calc
      (∑ j ∈ M, squareCutoff cutoff (Δ j)) ≤ ∑ _j ∈ M, (4 * cutoff ^ 2) := by
        apply Finset.sum_le_sum
        intro j _
        exact squareCutoff_le_four_sq' hcut (Δ j)
      _ = (M.card : ℝ) * (4 * cutoff ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G.card : ℝ) * (4 * cutoff ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast card_markedBins_le hb G
      _ ≤ (N : ℝ) * (4 * cutoff ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast hGcard
      _ ≤ δ₃ := hfour
  calc
    meshEnergy cutoff b (bridgePath n r (fun i => (x i : ℤ) - 1)) =
        ∑ j : Fin b, squareCutoff cutoff (Δ j) := hmesh
    _ = (∑ j ∈ M, squareCutoff cutoff (Δ j)) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M),
          squareCutoff cutoff (Δ j) := hsplitCut
    _ ≤ δ₃ + ∑ j ∈ Finset.univ.filter (fun j : Fin b => j ∉ M), (Δh j) ^ 2 :=
        add_le_add hmarked_le hnonM
    _ ≤ δ₃ + ∑ j : Fin b, (Δh j) ^ 2 :=
        add_le_add (le_refl δ₃) hnonM_le_V
    _ = (∑ j : Fin b, (Δh j) ^ 2) + δ₃ := by ring



private lemma smallStep_comp_perm {m : ℕ} (r : ℝ) (B : ℕ) (x : Fin m → ℕ)
    (p : Equiv.Perm (Fin m)) :
    smallStep r B (x ∘ p) = (smallStep r B x) ∘ p := by
  funext i
  simp [smallStep, rescaledStep]

private lemma mem_discardedPositions_comp {m : ℕ} (B : ℕ) (x : Fin m → ℕ)
    (p : Equiv.Perm (Fin m)) (i : Fin m) :
    i ∈ discardedPositions B (x ∘ p) ↔ p i ∈ discardedPositions B x := by
  simp [discardedPositions]

private lemma measure_le_of_uniform_perm_bound {m : ℕ}
    {μ : Measure (Fin m → ℕ)} [IsProbabilityMeasure μ]
    (hexch : ∀ p : Equiv.Perm (Fin m),
      μ.map (fun x => x ∘ p) = μ)
    {S : Set (Fin m → ℕ)} (hS : MeasurableSet S) {κ : ℝ}
    (hbound : ∀ x : Fin m → ℕ,
      (uniformOn (univ : Set (Equiv.Perm (Fin m)))) {p | x ∘ p ∈ S} ≤
        ENNReal.ofReal κ) :
    μ S ≤ ENNReal.ofReal κ := by
  classical
  let U : Measure (Equiv.Perm (Fin m)) := uniformOn (univ : Set (Equiv.Perm (Fin m)))
  have hUprob : IsProbabilityMeasure U := by
    dsimp only [U]
    infer_instance
  let F : (Fin m → ℕ) → Equiv.Perm (Fin m) → ℝ≥0∞ :=
    fun x p => S.indicator (1 : (Fin m → ℕ) → ℝ≥0∞) (x ∘ p)
  have hFmeas : AEMeasurable (Function.uncurry F) (μ.prod U) :=
    Measurable.of_discrete.aemeasurable
  have hinner : ∀ x : Fin m → ℕ,
      ∫⁻ p, F x p ∂U = U {p | x ∘ p ∈ S} := by
    intro x
    have hEq : (fun p => F x p) =
        ({p : Equiv.Perm (Fin m) | x ∘ p ∈ S}.indicator
          (1 : Equiv.Perm (Fin m) → ℝ≥0∞)) := by
      funext p
      simp [F, Set.indicator]
    rw [hEq, lintegral_indicator_one (MeasurableSet.of_discrete)]
  have hpconst : ∀ p : Equiv.Perm (Fin m), ∫⁻ x, F x p ∂μ = μ S := by
    intro p
    have hcomp : Measurable (fun x : Fin m → ℕ => x ∘ p) :=
      measurable_pi_iff.mpr (fun i => measurable_pi_apply (p i))
    have hg : Measurable (S.indicator (1 : (Fin m → ℕ) → ℝ≥0∞)) :=
      measurable_const.indicator hS
    calc
      ∫⁻ x, F x p ∂μ =
          ∫⁻ y, S.indicator (1 : (Fin m → ℕ) → ℝ≥0∞) y
            ∂(μ.map (fun x => x ∘ p)) := by
        rw [lintegral_map hg hcomp]
      _ = ∫⁻ y, S.indicator (1 : (Fin m → ℕ) → ℝ≥0∞) y ∂μ := by
        rw [hexch p]
      _ = μ S := lintegral_indicator_one hS
  have hswap := lintegral_lintegral_swap (μ := μ) (ν := U) (f := F) hFmeas
  calc
    μ S = ∫⁻ p, ∫⁻ x, F x p ∂μ ∂U := by
      have hconst : (fun p => ∫⁻ x, F x p ∂μ) = fun _ => μ S := funext hpconst
      rw [hconst, lintegral_const]
      simp
    _ = ∫⁻ x, ∫⁻ p, F x p ∂U ∂μ := hswap.symm
    _ ≤ ∫⁻ x, ENNReal.ofReal κ ∂μ := by
      apply lintegral_mono
      intro x
      simpa only [hinner x] using hbound x
    _ = ENNReal.ofReal κ := by simp



private lemma rescaledStep_comp_perm {m : ℕ} (r : ℝ) (x : Fin m → ℕ)
    (p : Equiv.Perm (Fin m)) :
    rescaledStep r (x ∘ p) = (rescaledStep r x) ∘ p := by
  funext i
  simp [rescaledStep]

private lemma sum_smallStep_comp_perm {m : ℕ} (r : ℝ) (B : ℕ) (x : Fin m → ℕ)
    (p : Equiv.Perm (Fin m)) :
    (∑ i, smallStep r B (x ∘ p) i) = ∑ i, smallStep r B x i := by
  rw [smallStep_comp_perm]
  exact Equiv.sum_comp p (fun i => smallStep r B x i)

private lemma sum_smallStep_sq_comp_perm {m : ℕ} (r : ℝ) (B : ℕ) (x : Fin m → ℕ)
    (p : Equiv.Perm (Fin m)) :
    (∑ i, (smallStep r B (x ∘ p) i) ^ 2) = ∑ i, (smallStep r B x i) ^ 2 := by
  rw [smallStep_comp_perm]
  exact Equiv.sum_comp p (fun i => (smallStep r B x i) ^ 2)

private lemma sum_rescaledStep_sq_comp_perm {m : ℕ} (r : ℝ) (x : Fin m → ℕ)
    (p : Equiv.Perm (Fin m)) :
    (∑ i, (rescaledStep r (x ∘ p) i) ^ 2) = ∑ i, (rescaledStep r x i) ^ 2 := by
  rw [rescaledStep_comp_perm]
  exact Equiv.sum_comp p (fun i => (rescaledStep r x i) ^ 2)

private lemma card_discardedPositions_comp_perm {m : ℕ} (B : ℕ) (x : Fin m → ℕ)
    (p : Equiv.Perm (Fin m)) :
    (discardedPositions B (x ∘ p)).card = (discardedPositions B x).card := by
  classical
  refine Finset.card_bij (fun i _ => p i) ?_ ?_ ?_
  · intro i hi
    exact (mem_discardedPositions_comp B x p i).mp hi
  · intro i1 _ i2 _ h
    exact p.injective h
  · intro j hj
    refine ⟨p.symm j, ?_, by simp⟩
    exact (mem_discardedPositions_comp B x p (p.symm j)).mpr (by simpa using hj)

private lemma eventually_meshEnergy_ge_le
    {N : ℕ → ℕ} {ν : ∀ j : ℕ, ProbabilityMeasure (Fin (N j + 1) → ℕ)} {r : ℕ → ℝ}
    {Q : ProbabilityMeasure (D 1 ℝ)} {T : LevyTriple}
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) =>
        bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _))
    {cutoff : ℝ} {b : ℕ}
    (hcontQ : ∀ᵐ f : D 1 ℝ ∂(Q : Measure (D 1 ℝ)),
      ContinuousAt (fun g : D 1 ℝ => meshEnergy cutoff b g) f)
    {c δq η' η : ℝ} (hδqltc : δq < c) (hη'pos : 0 < η') (hη : η' < η)
    (hQbound : (Q : Measure (D 1 ℝ))
      {f | δq < |meshEnergy cutoff b f - 2 * T.β|} ≤ ENNReal.ofReal η') :
    ∀ᶠ j in atTop,
      (ν j : Measure (Fin (N j + 1) → ℕ))
        {x | c ≤ |meshEnergy cutoff b
          (bridgePath (N j) (r j) fun i => (x i : ℤ) - 1) - 2 * T.β|} ≤
        ENNReal.ofReal η := by
  classical
  let μ : ∀ j : ℕ, Measure (Fin (N j + 1) → ℕ) :=
    fun j => (ν j : Measure (Fin (N j + 1) → ℕ))
  let X : ∀ j : ℕ, (Fin (N j + 1) → ℕ) → D 1 ℝ := fun j x =>
    bridgePath (N j) (r j) (fun i => (x i : ℤ) - 1)
  let P : ∀ j : ℕ, ProbabilityMeasure (D 1 ℝ) := fun j =>
    ⟨(μ j).map (X j), inferInstance⟩
  let Qp : ProbabilityMeasure (D 1 ℝ) :=
    ⟨(Q : Measure (D 1 ℝ)).map id, inferInstance⟩
  have hP : Tendsto P atTop (𝓝 Qp) := by
    simpa [P, Qp, X, μ] using hB.tendsto
  have hQpEq : (Qp : Measure (D 1 ℝ)) = (Q : Measure (D 1 ℝ)) := by
    simp [Qp, Measure.map_id]
  have hcontQp : ∀ᵐ f : D 1 ℝ ∂(Qp : Measure (D 1 ℝ)),
      ContinuousAt (fun g : D 1 ℝ => meshEnergy cutoff b g) f := by
    rw [hQpEq]
    exact hcontQ
  let h : D 1 ℝ → ℝ := fun f => meshEnergy cutoff b f
  have hmap : Tendsto (fun j => (P j).map h) atTop (𝓝 (Qp.map h)) :=
    BGW.Probability.tendsto_map_of_ae_continuousAt hP
      (fun _ => (measurable_meshEnergy' cutoff b).aemeasurable) hcontQp
  let F : Set ℝ := {y | c ≤ |y - 2 * T.β|}
  have hFclosed : IsClosed F := by
    apply isClosed_le continuous_const
    exact (continuous_id.sub continuous_const).abs
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hmap hFclosed
  have hQF : ((Qp.map h : ProbabilityMeasure ℝ) : Measure ℝ) F ≤ ENNReal.ofReal η' := by
    change Measure.map h (Qp : Measure (D 1 ℝ)) F ≤ ENNReal.ofReal η'
    rw [Measure.map_apply (measurable_meshEnergy' cutoff b) hFclosed.measurableSet]
    rw [hQpEq]
    refine (measure_mono ?_).trans hQbound
    intro f hf
    change c ≤ |meshEnergy cutoff b f - 2 * T.β| at hf
    exact lt_of_lt_of_le hδqltc hf
  have hηpos : 0 < η := lt_trans hη'pos hη
  have hof : ENNReal.ofReal η' < ENNReal.ofReal η :=
    (ENNReal.ofReal_lt_ofReal_iff hηpos).mpr hη
  have hlim_lt : atTop.limsup
      (fun j => ((P j).map h : Measure ℝ) F) < ENNReal.ofReal η :=
    hlim.trans_lt (hQF.trans_lt hof)
  have hev := eventually_lt_of_limsup_lt hlim_lt
  filter_upwards [hev] with j hj
  have hcompMeas : Measurable (fun x : Fin (N j + 1) → ℕ => h (X j x)) :=
    (measurable_meshEnergy' cutoff b).comp (Measurable.of_discrete)
  have hmapEq : Measure.map h (P j : Measure (D 1 ℝ)) =
      Measure.map (fun x : Fin (N j + 1) → ℕ => h (X j x)) (μ j) := by
    change Measure.map h (Measure.map (X j) (μ j)) =
      Measure.map (fun x => h (X j x)) (μ j)
    rw [Measure.map_map (measurable_meshEnergy' cutoff b) (Measurable.of_discrete)]
    rfl
  have hsetEq : (μ j) {x | c ≤ |h (X j x) - 2 * T.β|} =
      ((P j).map h : Measure ℝ) F := by
    rw [show ((P j).map h : Measure ℝ) = Measure.map h (P j : Measure (D 1 ℝ)) from rfl]
    rw [hmapEq, Measure.map_apply hcompMeas hFclosed.measurableSet]
    rfl
  rw [hsetEq]
  simpa [h, X, F] using hj.le


/-- The energy of the steps below a small multiple of the scale is close to `2 β` in probability. -/
theorem smallDegreeEnergy_converges (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (hN : Tendsto N atTop atTop)
    (hexch : ∀ j (p : Equiv.Perm (Fin (N j + 1))),
      (ν j : Measure (Fin (N j + 1) → ℕ)).map (fun x => x ∘ p) = (ν j : Measure (Fin (N j + 1) → ℕ)))
    (hsum : ∀ j, ∀ᵐ x ∂(ν j : Measure (Fin (N j + 1) → ℕ)), ∑ i, x i = N j)
    (hr : ∀ j, 0 < r j) (hr' : Tendsto r atTop atTop)
    (hB : TendstoInDistribution
      (fun j (x : Fin (N j + 1) → ℕ) => bridgePath (N j) (r j) fun i => (x i : ℤ) - 1)
      atTop id (fun j => (ν j : Measure (Fin (N j + 1) → ℕ))) (Q : Measure _)) :
    ∀ δ η : ℝ, 0 < δ → 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ᶠ j in atTop,
        (ν j : Measure (Fin (N j + 1) → ℕ))
          {x | δ < |smallDegreeEnergy ⌊ε * r j + 1⌋₊ x / (r j) ^ 2 - 2 * T.β|} ≤ ENNReal.ofReal η := by
  intro δ η hδ hη
  let η0 : ℝ := η / 16
  have hη0 : 0 < η0 := by dsimp [η0]; positivity
  obtain ⟨C, hCpos, htight⟩ :=
    exists_measure_energy_gt_le hN hexch hsum hr hr' hB (κ := η0) hη0
  obtain ⟨K, hKpos, hKbound⟩ := exists_measure_binIncrement_gt_le
  let δq : ℝ := δ / 8
  have hδqpos : 0 < δq := by dsimp [δq]; positivity
  let ηQ : ℝ := η0 / 2
  have hηQpos : 0 < ηQ := by dsimp [ηQ]; positivity
  obtain ⟨εclose, hεclosepos, hεclose⟩ :=
    IsBridgeLaw.meshEnergy_close hT hX hint hQ hδqpos hηQpos
  let ρ : ℝ := εclose
  have hρpos : 0 < ρ := hεclosepos
  have hKCpos : 0 < K * C := mul_pos hKpos hCpos
  let εK : ℝ := ηQ * ρ ^ 4 / (K * C)
  have hεKpos : 0 < εK := by dsimp [εK]; positivity
  let ε₀ : ℝ := min 1 εK
  have hε₀pos : 0 < ε₀ := lt_min zero_lt_one hεKpos
  refine ⟨ε₀, hε₀pos, ?_⟩
  intro ε hε hεle
  have hε1 : ε ≤ 1 := hεle.trans (min_le_left _ _)
  have hεKle : ε ≤ εK := hεle.trans (min_le_right _ _)
  have hKCε : K * C * ε ^ 2 / ρ ^ 4 ≤ ηQ := by
    rw [div_le_iff₀ (pow_pos hρpos 4)]
    have hε2 : ε ^ 2 ≤ ε := by nlinarith [sq_nonneg ε, hε.le, hε1]
    have h1 : K * C * ε ^ 2 ≤ K * C * ε :=
      mul_le_mul_of_nonneg_left hε2 hKCpos.le
    have h2 : K * C * ε ≤ K * C * εK :=
      mul_le_mul_of_nonneg_left hεKle hKCpos.le
    have h3 : K * C * εK = ηQ * ρ ^ 4 := by
      dsimp only [εK]
      field_simp [hKCpos.ne']
    linarith
  let Ncard : ℕ := ⌈C / ε ^ 2⌉₊
  have hNcardpos : 0 < Ncard := by
    dsimp only [Ncard]
    apply Nat.ceil_pos.mpr
    positivity
  let A : ℝ := 1 + C / ε
  have hApos : 0 < A := by dsimp [A]; positivity
  let ε'' : ℝ := min (ε / 16)
    (min ρ (min 1 (δ / (16 * ((Ncard : ℝ) + 1)))))
  have hNnonneg : 0 ≤ (Ncard : ℝ) := Nat.cast_nonneg _
  have hNdenpos : 0 < (Ncard : ℝ) + 1 := by linarith
  have hδdivpos : 0 < δ / (16 * ((Ncard : ℝ) + 1)) := by positivity
  have hε''pos : 0 < ε'' := by
    dsimp only [ε'']
    exact lt_min (by positivity) (lt_min hρpos (lt_min zero_lt_one hδdivpos))
  have hε''le_eps16 : ε'' ≤ ε / 16 := min_le_left _ _
  have hε''le_ρ : ε'' ≤ ρ := (min_le_right _ _).trans (min_le_left _ _)
  have hε''le_1 : ε'' ≤ 1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε''le_δdiv : ε'' ≤ δ / (16 * ((Ncard : ℝ) + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hfour : (Ncard : ℝ) * (4 * ε'' ^ 2) ≤ δ / 4 := by
    have hε''sq_le : ε'' ^ 2 ≤ ε'' := by nlinarith [hε''pos, hε''le_1]
    have hmul1 : (Ncard : ℝ) * (4 * ε'' ^ 2) ≤ (Ncard : ℝ) * (4 * ε'') := by
      apply mul_le_mul_of_nonneg_left _ hNnonneg
      nlinarith [hε''sq_le]
    have hmul2 : (Ncard : ℝ) * (4 * ε'') ≤
        (Ncard : ℝ) * (4 * (δ / (16 * ((Ncard : ℝ) + 1)))) := by
      apply mul_le_mul_of_nonneg_left _ hNnonneg
      nlinarith [hε''le_δdiv]
    have hcalc : (Ncard : ℝ) * (4 * (δ / (16 * ((Ncard : ℝ) + 1)))) ≤ δ / 4 := by
      have hfrac : (Ncard : ℝ) / ((Ncard : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hNdenpos]
        linarith
      have hrew : (Ncard : ℝ) * (4 * (δ / (16 * ((Ncard : ℝ) + 1)))) =
          (δ / 4) * ((Ncard : ℝ) / ((Ncard : ℝ) + 1)) := by
        field_simp [hNdenpos.ne']
        ring
      rw [hrew]
      have hδ4 : 0 ≤ δ / 4 := by positivity
      nlinarith
    linarith
  obtain ⟨b0E, hbE⟩ := exists_measure_binIncrement_sq_sub_le
    (C := C) (A := A) (δ := δ / 4) (κ := η0) (by positivity) hη0
  obtain ⟨b0M, hbM⟩ := exists_measure_markedBins_le
    (C := C) (A := A) (δ := δ / 4) (κ := η0) Ncard (by positivity) hη0
  obtain ⟨b0L, hbL⟩ := hKbound (C := C) (A := A) (h := ε) (ρ := ρ) (κ := ηQ)
    hCpos.le hε hρpos hηQpos
  have hQρevent : ∀ᶠ k : ℕ in atTop,
      (Q : Measure (D 1 ℝ)) {f | δq < |meshEnergy ρ (2 * k) f - 2 * T.β|} ≤
        ENNReal.ofReal ηQ :=
    hεclose ρ hρpos le_rfl
  have hQεevent : ∀ᶠ k : ℕ in atTop,
      (Q : Measure (D 1 ℝ)) {f | δq < |meshEnergy ε'' (2 * k) f - 2 * T.β|} ≤
        ENNReal.ofReal ηQ :=
    hεclose ε'' hε''pos hε''le_ρ
  obtain ⟨kQρ, hkQρ⟩ := eventually_atTop.mp hQρevent
  obtain ⟨kQε, hkQε⟩ := eventually_atTop.mp hQεevent
  let k : ℕ := max (max (max b0E b0M) b0L) (max (max kQρ kQε) 1)
  let b : ℕ := 2 * k
  have hbE0 : b0E ≤ b := by
    have h1 : b0E ≤ max b0E b0M := le_max_left _ _
    have h2 : max b0E b0M ≤ max (max b0E b0M) b0L := le_max_left _ _
    have h3 : max (max b0E b0M) b0L ≤ k := le_max_left _ _
    dsimp only [b]
    omega
  have hbM0 : b0M ≤ b := by
    have h1 : b0M ≤ max b0E b0M := le_max_right _ _
    have h2 : max b0E b0M ≤ max (max b0E b0M) b0L := le_max_left _ _
    have h3 : max (max b0E b0M) b0L ≤ k := le_max_left _ _
    dsimp only [b]
    omega
  have hbL0 : b0L ≤ b := by
    have h1 : b0L ≤ max (max b0E b0M) b0L := le_max_right _ _
    have h2 : max (max b0E b0M) b0L ≤ k := le_max_left _ _
    dsimp only [b]
    omega
  have hkQρk : kQρ ≤ k := by
    have h1 : kQρ ≤ max kQρ kQε := le_max_left _ _
    have h2 : max kQρ kQε ≤ max (max kQρ kQε) 1 := le_max_left _ _
    have h3 : max (max kQρ kQε) 1 ≤ k := le_max_right _ _
    exact le_trans h1 (le_trans h2 h3)
  have hkQεk : kQε ≤ k := by
    have h1 : kQε ≤ max kQρ kQε := le_max_right _ _
    have h2 : max kQρ kQε ≤ max (max kQρ kQε) 1 := le_max_left _ _
    have h3 : max (max kQρ kQε) 1 ≤ k := le_max_right _ _
    exact le_trans h1 (le_trans h2 h3)
  have hk1 : 1 ≤ k := by
    have h1 : 1 ≤ max (max kQρ kQε) 1 := le_max_right _ _
    have h2 : max (max kQρ kQε) 1 ≤ k := le_max_right _ _
    exact le_trans h1 h2
  have hbpos : 0 < b := by dsimp only [b]; omega
  have hQbρ : (Q : Measure (D 1 ℝ))
      {f | δq < |meshEnergy ρ b f - 2 * T.β|} ≤ ENNReal.ofReal ηQ := by
    simpa only [b] using hkQρ k hkQρk
  have hQbε : (Q : Measure (D 1 ℝ))
      {f | δq < |meshEnergy ε'' b f - 2 * T.β|} ≤ ENNReal.ofReal ηQ := by
    simpa only [b] using hkQε k hkQεk
  let R0 : ℝ := max (max 1 (1 / ε)) (4 * A / δ)
  have hR0pos : 0 < R0 := by
    have h1 : (0 : ℝ) < max 1 (1 / ε) :=
      lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    exact lt_of_lt_of_le h1 (le_max_left _ _)
  have hR0event : ∀ᶠ j : ℕ in atTop, R0 ≤ r j :=
    hr'.eventually (eventually_ge_atTop R0)
  have hBinitevent : ∀ᶠ j : ℕ in atTop,
      ∀ y : Fin (N j + 1) → ℝ, (∑ i, y i ^ 2) ≤ C → |∑ i, y i| ≤ A →
        (uniformOn (univ : Set (Equiv.Perm (Fin (N j + 1)))))
          {p | δ / 4 < |(∑ jb : Fin b, binIncrement (y ∘ p) b jb ^ 2) -
            ∑ i, y i ^ 2|} ≤ ENNReal.ofReal η0 :=
    hN.eventually (hbE b hbE0)
  have hBmevent : ∀ᶠ j : ℕ in atTop,
      ∀ (y : Fin (N j + 1) → ℝ) (G : Finset (Fin (N j + 1))),
        G.card ≤ Ncard → (∀ i ∈ G, y i = 0) →
        (∑ i, y i ^ 2) ≤ C → |∑ i, y i| ≤ A →
        (uniformOn (univ : Set (Equiv.Perm (Fin (N j + 1)))))
          {p | δ / 4 < ∑ jb ∈ Finset.univ.filter (fun jb : Fin b =>
            ∃ i : Fin (N j + 1), p i ∈ G ∧
              ⌊((N j : ℕ) : ℝ) * ((jb : ℝ) / b)⌋₊ ≤ (i : ℕ) ∧
                (i : ℕ) < ⌊((N j : ℕ) : ℝ) * (((jb : ℝ) + 1) / b)⌋₊),
            binIncrement (y ∘ p) b jb ^ 2} ≤ ENNReal.ofReal η0 :=
    hN.eventually (hbM b hbM0)
  have hBlevent : ∀ᶠ j : ℕ in atTop,
      ∀ y : Fin (N j + 1) → ℝ, (∀ i, |y i| ≤ ε) →
        (∑ i, y i ^ 2) ≤ C → |∑ i, y i| ≤ A →
        (uniformOn (univ : Set (Equiv.Perm (Fin (N j + 1)))))
          {p | ∃ jb : Fin b, ρ < |binIncrement (y ∘ p) b jb|} ≤
            ENNReal.ofReal (K * C * ε ^ 2 / ρ ^ 4 + ηQ) :=
    hN.eventually (hbL b hbL0)
  have hQρ_event := eventually_meshEnergy_ge_le (T := T) hB
    (bridge_ae_continuousAt_meshEnergy hT hX hint hQ ρ b)
    (c := δ / 4) (δq := δq) (η' := ηQ) (η := η0)
    (by dsimp [δq]; linarith) hηQpos (by dsimp [ηQ, η0]; linarith) hQbρ
  have hQε_event := eventually_meshEnergy_ge_le (T := T) hB
    (bridge_ae_continuousAt_meshEnergy hT hX hint hQ ε'' b)
    (c := δ / 4) (δq := δq) (η' := ηQ) (η := η0)
    (by dsimp [δq]; linarith) hηQpos (by dsimp [ηQ, η0]; linarith) hQbε
  filter_upwards [htight, hR0event, hBinitevent, hBmevent, hBlevent, hQρ_event, hQε_event]
    with j htight_j hRj hBi_j hBm_j hBl_j hQρ_j hQε_j
  let rj : ℝ := r j
  let B : ℕ := ⌊ε * rj + 1⌋₊
  let μ : Measure (Fin (N j + 1) → ℕ) := (ν j : Measure (Fin (N j + 1) → ℕ))
  have hrpos : 0 < rj := hr j
  have hr_one : 1 / rj ≤ 1 := by
    rw [div_le_one hrpos]
    have h1 : (1 : ℝ) ≤ max 1 (1 / ε) := le_max_left _ _
    have h2 : max 1 (1 / ε) ≤ R0 := le_max_left _ _
    exact le_trans (le_trans h1 h2) hRj
  have hr_eps : 1 / rj ≤ ε := by
    rw [div_le_iff₀ hrpos]
    have h1 : (1 / ε) ≤ max 1 (1 / ε) := le_max_right _ _
    have h2 : max 1 (1 / ε) ≤ R0 := le_max_left _ _
    have hge : 1 / ε ≤ rj := le_trans (le_trans h1 h2) hRj
    have hmul := mul_le_mul_of_nonneg_left hge hε.le
    have hcancel : ε * (1 / ε) = 1 := by field_simp [hε.ne']
    linarith
  have hAr : A / rj ≤ δ / 4 := by
    rw [div_le_iff₀ hrpos]
    have hge : 4 * A / δ ≤ rj := (le_max_right _ _).trans hRj
    have hδ4pos : 0 < δ / 4 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hge hδ4pos.le
    have hcalc : (δ / 4) * (4 * A / δ) = A := by
      field_simp [hδ.ne']
    linarith
  have hBgt : (B : ℝ) > ε * rj := by
    dsimp only [B]
    rw [Nat.floor_add_one (mul_pos hε hrpos).le]
    push_cast
    have := Nat.lt_floor_add_one (ε * rj)
    linarith
  have hBle : (B : ℝ) - 1 ≤ ε * rj := by
    dsimp only [B]
    rw [Nat.floor_add_one (mul_pos hε hrpos).le]
    push_cast
    have := Nat.floor_le (show 0 ≤ ε * rj by positivity)
    linarith
  let Tset : Set (Fin (N j + 1) → ℕ) :=
    {x | C < ∑ i, (rescaledStep rj x i) ^ 2}
  let SE : Set (Fin (N j + 1) → ℕ) :=
    {x | (∑ i, (smallStep rj B x i) ^ 2) ≤ C ∧
      |∑ i, smallStep rj B x i| ≤ A ∧
      δ / 4 < |(∑ jb : Fin b, binIncrement (smallStep rj B x) b jb ^ 2) -
        ∑ i, (smallStep rj B x i) ^ 2|}
  let SM : Set (Fin (N j + 1) → ℕ) :=
    {x | (∑ i, (rescaledStep rj x i) ^ 2) ≤ C ∧
      (discardedPositions B x).card ≤ Ncard ∧
      (∑ i, (smallStep rj B x i) ^ 2) ≤ C ∧
      |∑ i, smallStep rj B x i| ≤ A ∧
      δ / 4 < ∑ jb ∈ Finset.univ.filter (fun jb : Fin b =>
        markedBin b (discardedPositions B x) jb),
        binIncrement (smallStep rj B x) b jb ^ 2}
  let SL : Set (Fin (N j + 1) → ℕ) :=
    {x | (∀ i, |smallStep rj B x i| ≤ ε) ∧
      (∑ i, (smallStep rj B x i) ^ 2) ≤ C ∧
      |∑ i, smallStep rj B x i| ≤ A ∧
      ∃ jb : Fin b, ρ < |binIncrement (smallStep rj B x) b jb|}
  let Qρset : Set (Fin (N j + 1) → ℕ) :=
    {x | δ / 4 ≤ |meshEnergy ρ b
      (bridgePath (N j) rj fun i => (x i : ℤ) - 1) - 2 * T.β|}
  let Qεset : Set (Fin (N j + 1) → ℕ) :=
    {x | δ / 4 ≤ |meshEnergy ε'' b
      (bridgePath (N j) rj fun i => (x i : ℤ) - 1) - 2 * T.β|}
  have hTle : μ Tset ≤ ENNReal.ofReal η0 := by
    simpa [μ, Tset, rescaledStep] using htight_j
  have hSEle : μ SE ≤ ENNReal.ofReal η0 := by
    apply measure_le_of_uniform_perm_bound (hexch j) MeasurableSet.of_discrete
    intro x
    by_cases hpre : (∑ i, (smallStep rj B x i) ^ 2) ≤ C ∧
        |∑ i, smallStep rj B x i| ≤ A
    · have hset : {p : Equiv.Perm (Fin (N j + 1)) | x ∘ p ∈ SE} =
          {p : Equiv.Perm (Fin (N j + 1)) | δ / 4 < |(∑ jb : Fin b,
            binIncrement ((smallStep rj B x) ∘ p) b jb ^ 2) -
              ∑ i, (smallStep rj B x i) ^ 2|} := by
        ext p
        have h1 := sum_smallStep_sq_comp_perm rj B x p
        have h2 := sum_smallStep_comp_perm rj B x p
        have h3 := smallStep_comp_perm rj B x p
        simp only [SE, Set.mem_ofPred_eq]
        rw [h1, h2, h3]
        simp only [hpre.1, hpre.2, true_and]
      rw [hset]
      exact hBi_j (smallStep rj B x) hpre.1 hpre.2
    · have hempty : {p : Equiv.Perm (Fin (N j + 1)) | x ∘ p ∈ SE} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hx
        simp only [SE, Set.mem_ofPred_eq] at hx
        have h1 := sum_smallStep_sq_comp_perm rj B x p
        have h2 := sum_smallStep_comp_perm rj B x p
        apply hpre
        exact ⟨by simpa [h1] using hx.1, by simpa [h2] using hx.2.1⟩
      rw [hempty]
      simp
  have hSMle : μ SM ≤ ENNReal.ofReal η0 := by
    apply measure_le_of_uniform_perm_bound (hexch j) MeasurableSet.of_discrete
    intro x
    by_cases hpre : (∑ i, (rescaledStep rj x i) ^ 2) ≤ C ∧
        (discardedPositions B x).card ≤ Ncard ∧
        (∑ i, (smallStep rj B x i) ^ 2) ≤ C ∧
        |∑ i, smallStep rj B x i| ≤ A
    · let G : Finset (Fin (N j + 1)) := discardedPositions B x
      have hG : G.card ≤ Ncard := hpre.2.1
      have hzero : ∀ i ∈ G, smallStep rj B x i = 0 := by
        intro i hi
        exact smallStep_apply_of_gt rj B x (by simpa [G, discardedPositions] using hi)
      have hset : {p : Equiv.Perm (Fin (N j + 1)) | x ∘ p ∈ SM} =
          {p : Equiv.Perm (Fin (N j + 1)) |
            δ / 4 < ∑ jb ∈ Finset.univ.filter (fun jb : Fin b =>
              ∃ i : Fin (N j + 1), p i ∈ G ∧
                ⌊((N j : ℕ) : ℝ) * ((jb : ℝ) / b)⌋₊ ≤ (i : ℕ) ∧
                  (i : ℕ) < ⌊((N j : ℕ) : ℝ) * (((jb : ℝ) + 1) / b)⌋₊),
              binIncrement ((smallStep rj B x) ∘ p) b jb ^ 2} := by
        ext p
        have hcard := card_discardedPositions_comp_perm B x p
        have hsqR := sum_rescaledStep_sq_comp_perm rj x p
        have hsqS := sum_smallStep_sq_comp_perm rj B x p
        have hsumS := sum_smallStep_comp_perm rj B x p
        have hcomp := smallStep_comp_perm rj B x p
        simp only [SM, Set.mem_ofPred_eq]
        rw [hcard, hsqR, hsqS, hsumS, hcomp]
        simp only [hpre.1, hpre.2.1, hpre.2.2.1, hpre.2.2.2, true_and]
        have hfilt : Finset.univ.filter (fun jb : Fin b =>
              markedBin b (discardedPositions B (x ∘ p)) jb) =
            Finset.univ.filter (fun jb : Fin b =>
              ∃ i : Fin (N j + 1), p i ∈ G ∧
                ⌊((N j : ℕ) : ℝ) * ((jb : ℝ) / b)⌋₊ ≤ (i : ℕ) ∧
                  (i : ℕ) < ⌊((N j : ℕ) : ℝ) * (((jb : ℝ) + 1) / b)⌋₊) := by
          ext jb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, markedBin, binPositions,
            mem_discardedPositions_comp B x p]
          constructor
          · rintro ⟨i, hi, hiG⟩
            exact ⟨i, hiG, hi⟩
          · rintro ⟨i, hiG, hi⟩
            exact ⟨i, hi, hiG⟩
        rw [hfilt]
      rw [hset]
      exact hBm_j (smallStep rj B x) G hG hzero hpre.2.2.1 hpre.2.2.2
    · have hempty : {p : Equiv.Perm (Fin (N j + 1)) | x ∘ p ∈ SM} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hx
        simp only [SM, Set.mem_ofPred_eq] at hx
        have hsq := sum_rescaledStep_sq_comp_perm rj x p
        have hcard := card_discardedPositions_comp_perm B x p
        have hsqS := sum_smallStep_sq_comp_perm rj B x p
        have hsumS := sum_smallStep_comp_perm rj B x p
        apply hpre
        exact ⟨by simpa [hsq] using hx.1, by simpa [hcard] using hx.2.1,
          by simpa [hsqS] using hx.2.2.1, by simpa [hsumS] using hx.2.2.2.1⟩
      rw [hempty]
      simp
  have hSLle : μ SL ≤ ENNReal.ofReal η0 := by
    apply measure_le_of_uniform_perm_bound (hexch j) MeasurableSet.of_discrete
    intro x
    by_cases hpre : (∀ i, |smallStep rj B x i| ≤ ε) ∧
        (∑ i, (smallStep rj B x i) ^ 2) ≤ C ∧
        |∑ i, smallStep rj B x i| ≤ A
    · have hset : {p : Equiv.Perm (Fin (N j + 1)) | x ∘ p ∈ SL} =
          {p : Equiv.Perm (Fin (N j + 1)) |
            ∃ jb : Fin b, ρ < |binIncrement ((smallStep rj B x) ∘ p) b jb|} := by
        ext p
        have hsqS := sum_smallStep_sq_comp_perm rj B x p
        have hsumS := sum_smallStep_comp_perm rj B x p
        have hcomp := smallStep_comp_perm rj B x p
        simp only [SL, Set.mem_ofPred_eq]
        rw [hsqS, hsumS, hcomp]
        constructor
        · rintro ⟨_, _, _, hbad⟩
          exact hbad
        · intro hbad
          exact ⟨by intro i; exact hpre.1 (p i), hpre.2.1, hpre.2.2, hbad⟩
      rw [hset]
      exact (hBl_j (smallStep rj B x) hpre.1 hpre.2.1 hpre.2.2).trans
        (ENNReal.ofReal_le_ofReal (by
          have hηQeq : 2 * ηQ = η0 := by dsimp only [ηQ]; ring
          linarith))
    · have hempty : {p : Equiv.Perm (Fin (N j + 1)) | x ∘ p ∈ SL} = ∅ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hx
        simp only [SL, Set.mem_ofPred_eq] at hx
        have hsqS := sum_smallStep_sq_comp_perm rj B x p
        have hsumS := sum_smallStep_comp_perm rj B x p
        have hcomp := smallStep_comp_perm rj B x p
        apply hpre
        refine ⟨?_, by simpa [hsqS] using hx.2.1, by simpa [hsumS] using hx.2.2.1⟩
        intro i
        have hxi := hx.1 (p.symm i)
        rw [hcomp] at hxi
        simpa using hxi
      rw [hempty]
      simp
  have hQρle : μ Qρset ≤ ENNReal.ofReal η0 := by simpa [μ, Qρset] using hQρ_j
  have hQεle : μ Qεset ≤ ENNReal.ofReal η0 := by simpa [μ, Qεset] using hQε_j
  have hBad_sub : (ν j : Measure (Fin (N j + 1) → ℕ))
      {x | δ < |smallDegreeEnergy B x / (r j) ^ 2 - 2 * T.β|} ≤
      μ (Tset ∪ SE ∪ SM ∪ SL ∪ Qρset ∪ Qεset) := by
    refine measure_mono_ae ?_
    filter_upwards [hsum j] with x hsumx hx
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨⟨⟨⟨hT, hSE⟩, hSM⟩, hSL⟩, hQρ⟩, hQε⟩
    have hEorig : (∑ i, (rescaledStep rj x i) ^ 2) ≤ C := by
      by_contra h
      exact hT (by simpa [Tset] using lt_of_not_ge h)
    let E : ℝ := ∑ i, (smallStep rj B x i) ^ 2
    let V : ℝ := ∑ jb : Fin b, (binIncrement (smallStep rj B x) b jb) ^ 2
    let G : Finset (Fin (N j + 1)) := discardedPositions B x
    let Msum : ℝ := ∑ jb ∈ Finset.univ.filter (fun jb : Fin b => markedBin b G jb),
      (binIncrement (smallStep rj B x) b jb) ^ 2
    have hEsmall : E ≤ C := (smallStep_energy_le rj B x).trans hEorig
    have hsumSmall : |∑ i, smallStep rj B x i| ≤ A := by
      have h := abs_sum_smallStep_le rj B x hε hBgt hrpos (by omega : 1 ≤ N j + 1)
        hEorig (by simpa using hsumx)
      have h1 : 1 / rj ≤ 1 := hr_one
      dsimp only [A]
      linarith
    have hVbound : |V - E| ≤ δ / 4 := by
      apply le_of_not_gt
      intro hbad
      exact hSE (by
        simp only [SE, Set.mem_ofPred_eq]
        exact ⟨by simpa [E] using hEsmall, by simpa using hsumSmall,
          by simpa [V, E] using hbad⟩)
    have hGcard : G.card ≤ Ncard := by
      have h := discarded_card_le rj B x hε hBgt hrpos hEorig
      simpa [G, Ncard] using h
    have hMbound : Msum ≤ δ / 4 := by
      apply le_of_not_gt
      intro hbad
      exact hSM (by
        simp only [SM, Set.mem_ofPred_eq]
        exact ⟨hEorig, by simpa [G] using hGcard, by simpa [E] using hEsmall,
          by simpa using hsumSmall, by simpa [Msum, G] using hbad⟩)
    have habs : ∀ i, |smallStep rj B x i| ≤ ε :=
      smallStep_abs_le_of_eventually rj B x hε hrpos hr_eps hBle
    have hmax : ∀ jb : Fin b, |binIncrement (smallStep rj B x) b jb| ≤ ρ := by
      intro jb
      apply le_of_not_gt
      intro hbad
      exact hSL (by
        simp only [SL, Set.mem_ofPred_eq]
        exact ⟨habs, by simpa [E] using hEsmall, by simpa using hsumSmall, ⟨jb, hbad⟩⟩)
    have hSclose : |smallDegreeEnergy B x / rj ^ 2 - E| ≤ δ / 4 := by
      have hEq := smallDegreeEnergy_div_sq_eq (m := N j + 1) (r := rj) B hrpos.ne' x
      have hdiff : smallDegreeEnergy B x / rj ^ 2 - E =
          (∑ i, smallStep rj B x i) / rj := by
        rw [hEq]
        ring
      rw [hdiff, abs_div, abs_of_pos hrpos]
      exact (div_le_div_of_nonneg_right hsumSmall hrpos.le).trans hAr
    have hupper : E ≤ meshEnergy ρ b
        (bridgePath (N j) rj fun i => (x i : ℤ) - 1) + δ / 2 := by
      have h := meshEnergy_upper_bound hbpos rj ρ (δ / 4) (δ / 4) B x hρpos
        (by simpa [E, V] using hVbound)
        (by simpa [Msum, G] using hMbound)
        hmax
      linarith
    have hlower : meshEnergy ε'' b
        (bridgePath (N j) rj fun i => (x i : ℤ) - 1) ≤ E + δ / 2 := by
      have h := meshEnergy_lower_bound hbpos rj ε'' (δ / 4) B Ncard x hε''pos
        hGcard hfour
      have hVE := (abs_le.mp hVbound).2
      linarith
    have hQρ' : |meshEnergy ρ b
        (bridgePath (N j) rj fun i => (x i : ℤ) - 1) - 2 * T.β| < δ / 4 := by
      apply not_le.mp
      simpa [Qρset] using hQρ
    have hQε' : |meshEnergy ε'' b
        (bridgePath (N j) rj fun i => (x i : ℤ) - 1) - 2 * T.β| < δ / 4 := by
      apply not_le.mp
      simpa [Qεset] using hQε
    have hMρ := (abs_lt.mp hQρ').2
    have hMε := (abs_lt.mp hQε').1
    have hEabs : |E - 2 * T.β| < 3 * δ / 4 := by
      apply abs_lt.mpr
      constructor <;> linarith
    have htri := abs_add_le (smallDegreeEnergy B x / rj ^ 2 - E) (E - 2 * T.β)
    have htri' : |smallDegreeEnergy B x / rj ^ 2 - 2 * T.β| ≤
        |smallDegreeEnergy B x / rj ^ 2 - E| + |E - 2 * T.β| := by
      simpa only [sub_add_sub_cancel] using htri
    linarith
  have hU_sum : μ (Tset ∪ SE ∪ SM ∪ SL ∪ Qρset ∪ Qεset) ≤
      μ Tset + μ SE + μ SM + μ SL + μ Qρset + μ Qεset := by
    have h1 := measure_union_le (μ := μ) ((((Tset ∪ SE) ∪ SM) ∪ SL) ∪ Qρset) Qεset
    have h2 := measure_union_le (μ := μ) (((Tset ∪ SE) ∪ SM) ∪ SL) Qρset
    have h3 := measure_union_le (μ := μ) ((Tset ∪ SE) ∪ SM) SL
    have h4 := measure_union_le (μ := μ) (Tset ∪ SE) SM
    have h5 := measure_union_le (μ := μ) Tset SE
    calc
      μ (((((Tset ∪ SE) ∪ SM) ∪ SL) ∪ Qρset) ∪ Qεset)
          ≤ μ ((((Tset ∪ SE) ∪ SM) ∪ SL) ∪ Qρset) + μ Qεset := h1
      _ ≤ (μ (((Tset ∪ SE) ∪ SM) ∪ SL) + μ Qρset) + μ Qεset :=
            add_le_add h2 (le_refl _)
      _ ≤ ((μ ((Tset ∪ SE) ∪ SM) + μ SL) + μ Qρset) + μ Qεset :=
            add_le_add (add_le_add h3 (le_refl _)) (le_refl _)
      _ ≤ (((μ (Tset ∪ SE) + μ SM) + μ SL) + μ Qρset) + μ Qεset :=
            add_le_add (add_le_add (add_le_add h4 (le_refl _)) (le_refl _)) (le_refl _)
      _ ≤ ((((μ Tset + μ SE) + μ SM) + μ SL) + μ Qρset) + μ Qεset :=
            add_le_add (add_le_add (add_le_add (add_le_add h5 (le_refl _)) (le_refl _))
              (le_refl _)) (le_refl _)
      _ = μ Tset + μ SE + μ SM + μ SL + μ Qρset + μ Qεset := rfl
  have hsum_le : μ Tset + μ SE + μ SM + μ SL + μ Qρset + μ Qεset ≤
      ENNReal.ofReal η := by
    have hstep : μ Tset + μ SE + μ SM + μ SL + μ Qρset + μ Qεset ≤
        ENNReal.ofReal η0 + ENNReal.ofReal η0 + ENNReal.ofReal η0 +
          ENNReal.ofReal η0 + ENNReal.ofReal η0 + ENNReal.ofReal η0 := by
      exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hTle hSEle) hSMle)
        hSLle) hQρle) hQεle
    refine hstep.trans ?_
    have hof6 : ENNReal.ofReal η0 + ENNReal.ofReal η0 + ENNReal.ofReal η0 +
        ENNReal.ofReal η0 + ENNReal.ofReal η0 + ENNReal.ofReal η0 =
        ENNReal.ofReal (6 * η0) := by
      rw [← ENNReal.ofReal_add hη0.le hη0.le,
        ← ENNReal.ofReal_add (by positivity) hη0.le,
        ← ENNReal.ofReal_add (by positivity) hη0.le,
        ← ENNReal.ofReal_add (by positivity) hη0.le,
        ← ENNReal.ofReal_add (by positivity) hη0.le]
      congr 1
      ring
    rw [hof6]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [η0]
    linarith
  exact hBad_sub.trans (hU_sum.trans hsum_le)

end LevyMaps
