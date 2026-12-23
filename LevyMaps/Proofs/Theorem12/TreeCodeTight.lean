module

public import LevyMaps.Proofs.Theorem12.TreeCode
public import LevyMaps.Proofs.Theorem12.GridPath
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.CompactOpen

/-!
# Tightness of the distances in maps coded by labelled trees
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval

private lemma treeCode_gridMatrix_eq_gridPath (n : ℕ) (x : ℕ → ℕ → ℝ) (s t : I) :
    gridMatrix n x (s, t) = gridPath n (fun i => gridPath n (x i) t) s := by
  change (∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
    gridWeight n i s * gridWeight n l t * x i l) =
    ∑ i ∈ Finset.range (n + 1),
      gridWeight n i s * ∑ l ∈ Finset.range (n + 1), gridWeight n l t * x i l
  simp only [Finset.mul_sum, mul_assoc]

private lemma treeCode_gridMatrix_eq_of_grid {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ → ℝ) {i l : ℕ}
    (s t : I) (hs : (s : ℝ) = i / M) (ht : (t : ℝ) = l / M) :
    gridMatrix M x (s, t) = x i l := by
  rw [treeCode_gridMatrix_eq_gridPath, gridPath_div hM _ s hs, gridPath_div hM _ t ht]

private lemma treeCode_gridMatrix_zero_zero {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ → ℝ) :
    gridMatrix M x ((0 : I), (0 : I)) = x 0 0 := by
  apply treeCode_gridMatrix_eq_of_grid hM x (0 : I) (0 : I)
  · simp
  · simp

private lemma treeCode_gridMatrix_sub_le_of_grid {M : ℕ} (hM : 0 < M) (x : ℕ → ℕ → ℝ)
    {D : ℝ} (s t s' t' : I)
    (hgrid : ∀ i ≤ M, ∀ l ≤ M, ∀ i' ≤ M, ∀ l' ≤ M,
      |(M : ℝ) * (s : ℝ) - i| < 1 → |(M : ℝ) * (t : ℝ) - l| < 1 →
      |(M : ℝ) * (s' : ℝ) - i'| < 1 → |(M : ℝ) * (t' : ℝ) - l'| < 1 →
      |x i l - x i' l'| ≤ D) :
    |gridMatrix M x (s, t) - gridMatrix M x (s', t')| ≤ D := by
  have hconv : ∀ i ≤ M, ∀ l ≤ M, |(M : ℝ) * (s : ℝ) - i| < 1 →
      |(M : ℝ) * (t : ℝ) - l| < 1 →
      |gridMatrix M x (s', t') - x i l| ≤ D := by
    intro i hi l hl hsi htl
    have hinner : ∀ i' ≤ M, |(M : ℝ) * (s' : ℝ) - i'| < 1 →
        |gridPath M (x i') t' - x i l| ≤ D := by
      intro i' hi' hs'i'
      apply abs_gridPath_sub_le hM (x i') t' (x i l)
      intro l' hl' ht'l'
      have h := hgrid i hi l hl i' hi' l' hl' hsi htl hs'i' ht'l'
      rw [abs_sub_comm]
      exact h
    have hmat := treeCode_gridMatrix_eq_gridPath M x s' t'
    rw [hmat]
    exact abs_gridPath_sub_le hM _ s' (x i l) (fun i' hi' hs'i' => hinner i' hi' hs'i')
  have hout := abs_gridMatrix_sub_le hM x s t (gridMatrix M x (s', t')) (ε := D)
    (fun i hi l hl hsi htl => by
      rw [abs_sub_comm]
      exact hconv i hi l hl hsi htl)
  exact hout

private noncomputable def treeCodeGridTime (M i : ℕ) (hM : 0 < M) (hi : i ≤ M) : I :=
  ⟨(i : ℝ) / (M : ℝ), div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg M), by
    rw [div_le_one (Nat.cast_pos.mpr hM)]
    exact_mod_cast hi⟩

private lemma cornerDist_abs_sub_le {t : TreeCode} {d : ℕ → ℕ → ℕ} (hcd : t.IsCornerDist d)
    (i l i' l' : ℕ) :
    |(d i l : ℝ) - (d i' l' : ℝ)| ≤ (d i i' : ℝ) + (d l l' : ℝ) := by
  have h1 : (d i l : ℝ) - (d i' l' : ℝ) ≤ (d i i' : ℝ) + (d l l' : ℝ) := by
    have hle1 : d i l ≤ d i i' + d i' l := hcd.triangle i i' l
    have hle2 : d i' l ≤ d i' l' + d l' l := hcd.triangle i' l' l
    have hcomm : d l' l = d l l' := hcd.comm l' l
    have hcast : (d i l : ℝ) ≤ (d i i' : ℝ) + (d i' l : ℝ) := by exact_mod_cast hle1
    have hcast2 : (d i' l : ℝ) ≤ (d i' l' : ℝ) + (d l l' : ℝ) := by
      have h := hle2
      rw [hcomm] at h
      exact_mod_cast h
    linarith
  have h2 : (d i' l' : ℝ) - (d i l : ℝ) ≤ (d i i' : ℝ) + (d l l' : ℝ) := by
    have hle1 : d i' l' ≤ d i' i + d i l' := hcd.triangle i' i l'
    have hle2 : d i l' ≤ d i l + d l l' := hcd.triangle i l l'
    have hcomm : d i' i = d i i' := hcd.comm i' i
    have hcast : (d i' l' : ℝ) ≤ (d i i' : ℝ) + (d i l' : ℝ) := by
      have h := hle1
      rw [hcomm] at h
      exact_mod_cast h
    have hcast2 : (d i l' : ℝ) ≤ (d i l : ℝ) + (d l l' : ℝ) := by exact_mod_cast hle2
    linarith
  rw [abs_le]
  exact ⟨by linarith, h1⟩

private lemma cornerDist_div_le_of_labels
    {M : ℕ} (hM0 : 0 < M) (_hM2 : 2 ≤ M)
    {t : TreeCode} {d : ℕ → ℕ → ℕ} (hsize : t.size = M) (hcd : t.IsCornerDist d)
    {r : ℝ} (hr : 0 < r) {Z : C(I, ℝ)}
    (hZgrid : ∀ i (hi : i ≤ M), Z (treeCodeGridTime M i hM0 hi) = (t.label i : ℝ) / √(2 * r))
    {δ η : ℝ} (_hδ : 0 < δ) (hη : 0 ≤ η)
    (hosc : ∀ u v : I, |(u : ℝ) - (v : ℝ)| ≤ δ → |Z u - Z v| ≤ η)
    {i j : ℕ} (hi : i ≤ M) (hj : j ≤ M)
    (hij : |(i : ℝ) - (j : ℝ)| / (M : ℝ) ≤ δ) :
    (d i j : ℝ) / √(2 * r) ≤ 2 * η + 2 / √(2 * r) := by
  let sc := √(2 * r)
  have hsc : 0 < sc := by dsimp [sc]; positivity
  let a := min i j
  let b := max i j
  have hab : a ≤ b := min_le_max
  have haM : a ≤ M := (min_le_left _ _).trans hi
  have hbM : b ≤ M := max_le hi hj
  have hdij : d i j = d a b := by
    rcases le_total i j with h | h
    · simp [a, b, h]
    · have hb : b = i := max_eq_left h
      have ha : a = j := min_eq_right h
      rw [hb, ha]
      exact hcd.comm i j
  by_cases hab_eq : a = b
  · have hself : d a b = 0 := by rw [hab_eq, hcd.self b]
    rw [hdij, hself]
    have hzero : (0 : ℝ) ≤ 2 * η + 2 / √(2 * r) := by
      have h2 : (0 : ℝ) ≤ 2 / √(2 * r) := by positivity
      linarith
    simpa using hzero
  · have hab_lt : a < b := lt_of_le_of_ne hab hab_eq
    let S : Finset ℕ := Finset.Icc a b
    have hSne : S.Nonempty := Finset.nonempty_Icc.mpr hab
    let m : ℤ := S.inf' hSne t.label
    have hmle : ∀ l ∈ S, m ≤ t.label l := fun l hl => Finset.inf'_le t.label hl
    have hbound := hcd.le_label a b hab (by rw [hsize]; exact hbM) m
      (fun l hal hlb => hmle l (Finset.mem_Icc.mpr ⟨hal, hlb⟩))
    have hcast : (d a b : ℝ) ≤ (t.label a : ℝ) + (t.label b : ℝ) - 2 * (m : ℝ) + 2 := by
      exact_mod_cast hbound
    obtain ⟨k, hkS, hkm⟩ := Finset.exists_mem_eq_inf' hSne t.label
    have hm_eq : m = t.label k := hkm
    have hak : a ≤ k := (Finset.mem_Icc.mp hkS).1
    have hkb : k ≤ b := (Finset.mem_Icc.mp hkS).2
    have hkM : k ≤ M := hkb.trans hbM
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
    have hba_abs : |(b : ℝ) - (a : ℝ)| = |(i : ℝ) - (j : ℝ)| := by
      rcases le_total i j with h | h
      · have ha : a = i := min_eq_left h
        have hb : b = j := max_eq_right h
        rw [ha, hb, abs_sub_comm]
      · have ha : a = j := min_eq_right h
        have hb : b = i := max_eq_left h
        rw [ha, hb]
    have hba_nonneg : (0 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      exact sub_nonneg.mpr (by exact_mod_cast hab)
    have h_ak : |(a : ℝ) - (k : ℝ)| ≤ |(i : ℝ) - (j : ℝ)| := by
      have hakR : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hak
      calc
        |(a : ℝ) - (k : ℝ)| = (k : ℝ) - (a : ℝ) := by
          rw [abs_of_nonpos (by linarith)]
          ring
        _ ≤ (b : ℝ) - (a : ℝ) := by
          have hkbR : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
          linarith
        _ = |(b : ℝ) - (a : ℝ)| := (abs_of_nonneg hba_nonneg).symm
        _ = |(i : ℝ) - (j : ℝ)| := hba_abs
    have h_bk : |(b : ℝ) - (k : ℝ)| ≤ |(i : ℝ) - (j : ℝ)| := by
      have hkbR : (k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hkb
      have hakR : (a : ℝ) ≤ (k : ℝ) := by exact_mod_cast hak
      calc
        |(b : ℝ) - (k : ℝ)| = (b : ℝ) - (k : ℝ) := abs_of_nonneg (by linarith)
        _ ≤ (b : ℝ) - (a : ℝ) := by linarith
        _ = |(b : ℝ) - (a : ℝ)| := (abs_of_nonneg hba_nonneg).symm
        _ = |(i : ℝ) - (j : ℝ)| := hba_abs
    have hclose_a : |(treeCodeGridTime M a hM0 haM : ℝ) -
        (treeCodeGridTime M k hM0 hkM : ℝ)| ≤ δ := by
      change |(a : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ)| ≤ δ
      rw [← sub_div, abs_div, abs_of_pos hMpos]
      exact (div_le_div_of_nonneg_right h_ak hMpos.le).trans hij
    have hclose_b : |(treeCodeGridTime M b hM0 hbM : ℝ) -
        (treeCodeGridTime M k hM0 hkM : ℝ)| ≤ δ := by
      change |(b : ℝ) / (M : ℝ) - (k : ℝ) / (M : ℝ)| ≤ δ
      rw [← sub_div, abs_div, abs_of_pos hMpos]
      exact (div_le_div_of_nonneg_right h_bk hMpos.le).trans hij
    have hZa : Z (treeCodeGridTime M a hM0 haM) = (t.label a : ℝ) / sc := hZgrid a haM
    have hZb : Z (treeCodeGridTime M b hM0 hbM) = (t.label b : ℝ) / sc := hZgrid b hbM
    have hZk : Z (treeCodeGridTime M k hM0 hkM) = (m : ℝ) / sc := by
      rw [hZgrid k hkM, ← hm_eq]
    have hosc_a : |(t.label a : ℝ) / sc - (m : ℝ) / sc| ≤ η := by
      have h := hosc (treeCodeGridTime M a hM0 haM) (treeCodeGridTime M k hM0 hkM) hclose_a
      simpa only [hZa, hZk] using h
    have hosc_b : |(t.label b : ℝ) / sc - (m : ℝ) / sc| ≤ η := by
      have h := hosc (treeCodeGridTime M b hM0 hbM) (treeCodeGridTime M k hM0 hkM) hclose_b
      simpa only [hZb, hZk] using h
    have hcast_div : (d a b : ℝ) / sc ≤
        (t.label a : ℝ) / sc + (t.label b : ℝ) / sc - 2 * ((m : ℝ) / sc) + 2 / sc := by
      have hmul := mul_le_mul_of_nonneg_right hcast (inv_nonneg.mpr hsc.le)
      have htarget : (t.label a : ℝ) / sc + (t.label b : ℝ) / sc -
            2 * ((m : ℝ) / sc) + 2 / sc =
          ((t.label a : ℝ) + (t.label b : ℝ) - 2 * (m : ℝ) + 2) * sc⁻¹ := by ring
      rw [show (d a b : ℝ) / sc = (d a b : ℝ) * sc⁻¹ by ring, htarget]
      exact hmul
    have ha_le : (t.label a : ℝ) / sc - (m : ℝ) / sc ≤ η :=
      (le_abs_self _).trans hosc_a
    have hb_le : (t.label b : ℝ) / sc - (m : ℝ) / sc ≤ η :=
      (le_abs_self _).trans hosc_b
    rw [hdij]
    have hsplit : (t.label a : ℝ) / sc + (t.label b : ℝ) / sc -
          2 * ((m : ℝ) / sc) + 2 / sc =
        ((t.label a : ℝ) / sc - (m : ℝ) / sc) +
          ((t.label b : ℝ) / sc - (m : ℝ) / sc) + 2 / sc := by ring
    rw [hsplit] at hcast_div
    linarith

private lemma grid_index_close_of_close {M : ℕ} (hM0 : 0 < M) {δ : ℝ}
    (hsmall : (2 : ℝ) / (M : ℝ) ≤ δ / 2) {s s' : I}
    (hss' : |(s : ℝ) - (s' : ℝ)| ≤ δ / 2)
    {i i' : ℕ} (hsi : |(M : ℝ) * (s : ℝ) - i| < 1)
    (hs'i' : |(M : ℝ) * (s' : ℝ) - i'| < 1) :
    |(i : ℝ) - (i' : ℝ)| / (M : ℝ) ≤ δ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM0
  have hdiff : |(i : ℝ) - (i' : ℝ)| ≤ 2 + (M : ℝ) * |(s : ℝ) - (s' : ℝ)| := by
    have h1 : |(i : ℝ) - (M : ℝ) * (s : ℝ)| < 1 := by
      rw [abs_sub_comm]
      exact hsi
    have h2 : |(M : ℝ) * (s' : ℝ) - (i' : ℝ)| < 1 := hs'i'
    calc
      |(i : ℝ) - (i' : ℝ)| ≤ |(i : ℝ) - (M : ℝ) * (s' : ℝ)| +
          |(M : ℝ) * (s' : ℝ) - (i' : ℝ)| := abs_sub_le _ _ _
      _ ≤ (|(i : ℝ) - (M : ℝ) * (s : ℝ)| +
          |(M : ℝ) * (s : ℝ) - (M : ℝ) * (s' : ℝ)|) +
          |(M : ℝ) * (s' : ℝ) - (i' : ℝ)| := by
            gcongr
            exact abs_sub_le _ _ _
      _ = |(i : ℝ) - (M : ℝ) * (s : ℝ)| +
          (M : ℝ) * |(s : ℝ) - (s' : ℝ)| +
          |(M : ℝ) * (s' : ℝ) - (i' : ℝ)| := by
            rw [← mul_sub, abs_mul, abs_of_pos hMpos]
      _ ≤ 1 + (M : ℝ) * |(s : ℝ) - (s' : ℝ)| + 1 := by linarith
      _ = 2 + (M : ℝ) * |(s : ℝ) - (s' : ℝ)| := by ring
  rw [div_le_iff₀ hMpos]
  have hmain : |(i : ℝ) - (i' : ℝ)| ≤ (M : ℝ) * δ := by
    calc
      |(i : ℝ) - (i' : ℝ)| ≤ 2 + (M : ℝ) * |(s : ℝ) - (s' : ℝ)| := hdiff
      _ ≤ 2 + (M : ℝ) * (δ / 2) := by
            have h := mul_le_mul_of_nonneg_left hss' hMpos.le
            linarith
      _ ≤ (M : ℝ) * (δ / 2) + (M : ℝ) * (δ / 2) := by
            have h2 : (2 : ℝ) ≤ (M : ℝ) * (δ / 2) := by
              have h := hsmall
              rw [div_le_iff₀ hMpos, mul_comm] at h
              exact h
            linarith
      _ = (M : ℝ) * δ := by ring
  simpa [mul_comm] using hmain

private lemma gridMatrix_sub_le_of_cornerDist
    {M : ℕ} (hM0 : 0 < M) (hM2 : 2 ≤ M)
    {t : TreeCode} {d : ℕ → ℕ → ℕ} (hsize : t.size = M) (hcd : t.IsCornerDist d)
    {r : ℝ} (hr : 0 < r) {Z : C(I, ℝ)}
    (hZgrid : ∀ i (hi : i ≤ M), Z (treeCodeGridTime M i hM0 hi) = (t.label i : ℝ) / √(2 * r))
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (hosc : ∀ u v : I, |(u : ℝ) - (v : ℝ)| ≤ δ → |Z u - Z v| ≤ η)
    (hsmall : (2 : ℝ) / (M : ℝ) ≤ δ / 2)
    {s u s' u' : I} (hdist : dist (s, u) (s', u') ≤ δ / 2) :
    |gridMatrix M (fun i l => (d i l : ℝ) / √(2 * r)) (s, u) -
      gridMatrix M (fun i l => (d i l : ℝ) / √(2 * r)) (s', u')| ≤ 4 * η + 4 / √(2 * r) := by
  let sc := √(2 * r)
  have hsc : 0 < sc := by dsimp [sc]; positivity
  have hdist' := hdist
  rw [Prod.dist_eq, max_le_iff] at hdist'
  have hss' : |(s : ℝ) - (s' : ℝ)| ≤ δ / 2 := by
    have h := hdist'.1
    simpa [Subtype.dist_eq, Real.dist_eq] using h
  have huu' : |(u : ℝ) - (u' : ℝ)| ≤ δ / 2 := by
    have h := hdist'.2
    simpa [Subtype.dist_eq, Real.dist_eq] using h
  apply treeCode_gridMatrix_sub_le_of_grid hM0 (fun i l => (d i l : ℝ) / sc)
  intro i hi l hl i' hi' l' hl' hsi htl hs'i' ht'l'
  have hii' : |(i : ℝ) - (i' : ℝ)| / (M : ℝ) ≤ δ :=
    grid_index_close_of_close hM0 hsmall hss' hsi hs'i'
  have hll' : |(l : ℝ) - (l' : ℝ)| / (M : ℝ) ≤ δ :=
    grid_index_close_of_close hM0 hsmall huu' htl ht'l'
  have hbound_i : (d i i' : ℝ) / sc ≤ 2 * η + 2 / sc :=
    cornerDist_div_le_of_labels hM0 hM2 hsize hcd hr hZgrid hδ hη hosc hi hi' hii'
  have hbound_l : (d l l' : ℝ) / sc ≤ 2 * η + 2 / sc :=
    cornerDist_div_le_of_labels hM0 hM2 hsize hcd hr hZgrid hδ hη hosc hl hl' hll'
  have htri := cornerDist_abs_sub_le hcd i l i' l'
  calc
    |(d i l : ℝ) / sc - (d i' l' : ℝ) / sc|
        = |(d i l : ℝ) - (d i' l' : ℝ)| / sc := by
          rw [← sub_div, abs_div, abs_of_pos hsc]
    _ ≤ ((d i i' : ℝ) + (d l l' : ℝ)) / sc :=
          div_le_div_of_nonneg_right htri hsc.le
    _ = (d i i' : ℝ) / sc + (d l l' : ℝ) / sc := by ring
    _ ≤ (2 * η + 2 / sc) + (2 * η + 2 / sc) := add_le_add hbound_i hbound_l
    _ = 4 * η + 4 / sc := by ring

private lemma gridMatrix_cornerDist_apply_zero {M : ℕ} (hM0 : 0 < M)
    {t : TreeCode} {d : ℕ → ℕ → ℕ} (hcd : t.IsCornerDist d) {r : ℝ} (_hr : 0 < r) :
    gridMatrix M (fun i l => (d i l : ℝ) / √(2 * r)) ((0 : I), (0 : I)) = 0 := by
  rw [treeCode_gridMatrix_zero_zero hM0]
  have hself : d 0 0 = 0 := hcd.self 0
  simp [hself]

private lemma exists_modulus_of_isCompact_continuousMap
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {K : Set C(X, ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f ∈ K, ∀ x y : X, dist x y ≤ δ → |f x - f y| ≤ ε := by
  have hKc : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous fun p : K × X => p.1.1 p.2 := by
    have h1 : Continuous fun p : K × X => p.1.1 := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous fun p : K × X => p.2 := continuous_snd
    exact (ContinuousEval.continuous_eval (F := C(X, ℝ)) (X := X) (Y := ℝ)).comp
      (h1.prodMk h2)
  have hunif : UniformContinuous fun p : K × X => p.1.1 p.2 :=
    CompactSpace.uniformContinuous_of_continuous hcont
  rw [Metric.uniformContinuous_iff_le] at hunif
  obtain ⟨δ, hδ, hmod⟩ := hunif ε hε
  refine ⟨δ, hδ, fun f hf x y hxy => ?_⟩
  have h : dist ((⟨f, hf⟩ : K), x) ((⟨f, hf⟩ : K), y) ≤ δ := by
    rw [Prod.dist_eq]
    simpa using hxy
  simpa [Real.dist_eq] using hmod h

private lemma exists_isCompact_anchored_moduli (δ : ℕ → ℝ) (hδ : ∀ p, 0 < δ p) :
    ∃ K : Set C(I × I, ℝ), IsCompact K ∧
      ∀ f : C(I × I, ℝ), f ((0 : I), (0 : I)) = 0 →
        (∀ p : ℕ, ∀ x y : I × I, dist x y ≤ δ p → |f x - f y| ≤ 1 / (p + 1 : ℝ)) →
        f ∈ K := by
  let X := I × I
  let z : X := ((0 : I), (0 : I))
  let A : Set (BoundedContinuousFunction X ℝ) := {f | f z = 0 ∧ ∀ p : ℕ, ∀ x y : X,
    dist x y ≤ δ p → |f x - f y| ≤ 1 / (p + 1 : ℝ)}
  have heval (x : X) : Continuous fun f : BoundedContinuousFunction X ℝ => f x :=
    (continuous_apply x).comp BoundedContinuousFunction.continuous_coe
  have hcond : IsClosed {f : BoundedContinuousFunction X ℝ | ∀ p : ℕ, ∀ x y : X,
      dist x y ≤ δ p → |f x - f y| ≤ 1 / (p + 1 : ℝ)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun p => isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_iInter fun _ => isClosed_le ((heval x).sub (heval y)).abs continuous_const
  have hclosed : IsClosed A := (isClosed_eq (heval z) continuous_const).inter hcond
  let N : ℕ := ⌈(1 : ℝ) / δ 0⌉₊
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast (Nat.ceil_pos.mpr (div_pos one_pos (hδ 0)))
  have hNstep : (1 : ℝ) / (N : ℝ) ≤ δ 0 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) * δ 0 :=
      (div_le_iff₀ (hδ 0)).mp (Nat.le_ceil ((1 : ℝ) / δ 0))
    rw [div_le_iff₀ hNpos, mul_comm (δ 0) (N : ℝ)]
    exact h1
  let c : ℕ → I := fun k =>
    ⟨min 1 ((k : ℝ) / (N : ℝ)),
      le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) hNpos.le),
      min_le_left _ _⟩
  have hc_eq (k : ℕ) (hk : k ≤ N) : (c k : ℝ) = (k : ℝ) / (N : ℝ) := by
    have hkR : (k : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hNpos]
      exact_mod_cast hk
    simpa [c] using min_eq_right hkR
  have hc0 : c 0 = 0 := by
    apply Subtype.ext
    simp [c]
  have hcN : c N = 1 := by
    apply Subtype.ext
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    simp [c, hNne]
  have hbound (f : BoundedContinuousFunction X ℝ) (t : X) (hf : f ∈ A) :
      f t ∈ Set.Icc (-(N : ℝ)) (N : ℝ) := by
    let u : ℕ → X := fun k => (c k * t.1, c k * t.2)
    have hu0 : u 0 = z := by
      simp [u, z, hc0]
    have huN : u N = t := by
      simp [u, hcN]
    have hstep (k : ℕ) (hk : k < N) : dist (u (k + 1)) (u k) ≤ δ 0 := by
      have hk1 : k + 1 ≤ N := Nat.succ_le_of_lt hk
      have hdiff : (c (k + 1) : ℝ) - (c k : ℝ) = 1 / (N : ℝ) := by
        rw [hc_eq (k + 1) hk1, hc_eq k (Nat.le_of_lt hk)]
        push_cast
        field_simp [hNpos.ne']
        ring
      have hcoord (a : I) : dist ((c (k + 1) * a : I)) (c k * a) ≤ δ 0 := by
        rw [Subtype.dist_eq, Real.dist_eq]
        have hcoec : ((c (k + 1) * a : I) : ℝ) - ((c k * a : I) : ℝ) =
            ((c (k + 1) : ℝ) - (c k : ℝ)) * (a : ℝ) := by
          simp only [Set.Icc.coe_mul]
          ring
        rw [hcoec, hdiff, abs_mul, abs_of_nonneg (one_div_pos.mpr hNpos).le,
          abs_of_nonneg a.2.1]
        calc (1 / (N : ℝ)) * (a : ℝ) ≤ (1 / (N : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left a.2.2 (by positivity)
          _ = 1 / (N : ℝ) := by ring
          _ ≤ δ 0 := hNstep
      rw [Prod.dist_eq]
      exact max_le (hcoord t.1) (hcoord t.2)
    have hbound_u : ∀ k ≤ N, |f (u k)| ≤ (k : ℝ) := by
      intro k hk
      induction k with
      | zero =>
          rw [hu0, hf.1]
          simp
      | succ k ih =>
          have hklt : k < N := Nat.lt_of_succ_le hk
          have hih := ih (Nat.le_of_succ_le hk)
          have hmod := hf.2 0 (u (k + 1)) (u k) (hstep k hklt)
          have hmod1 : |f (u (k + 1)) - f (u k)| ≤ 1 := by simpa using hmod
          have habs : |f (u (k + 1))| ≤ |f (u (k + 1)) - f (u k)| + |f (u k)| := by
            have h := abs_add_le (f (u (k + 1)) - f (u k)) (f (u k))
            simpa [sub_add_cancel] using h
          push_cast
          linarith
    have hNle : |f t| ≤ (N : ℝ) := by
      have h := hbound_u N le_rfl
      rwa [huN] at h
    exact abs_le.mp hNle
  have heq : Equicontinuous ((↑) : A → X → ℝ) := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨p, hp⟩ := exists_nat_one_div_lt hε
    refine ⟨δ p, hδ p, ?_⟩
    intro y hy f
    change |f.1 x - f.1 y| < ε
    have hd : dist x y ≤ δ p := by
      rw [dist_comm]
      exact hy.le
    exact (f.2.2 p x y hd).trans_lt hp
  have hA : IsCompact A := BoundedContinuousFunction.arzela_ascoli₂
    (Set.Icc (-(N : ℝ)) (N : ℝ)) isCompact_Icc A hclosed hbound heq
  let e := ContinuousMap.isometryEquivBoundedOfCompact X ℝ
  refine ⟨e.symm '' A, hA.image e.symm.continuous, ?_⟩
  intro f hf0 hf
  refine ⟨e f, ⟨?_, ?_⟩, e.symm_apply_apply f⟩
  · simpa [e] using hf0
  · intro p x y hxy
    simpa [e] using hf p x y hxy

private lemma exists_modulus_scale_of_probabilityMeasure
    {μ : Measure C(I × I, ℝ)} [IsProbabilityMeasure μ]
    {b : ENNReal} (hb : 0 < b) {B : ℝ} (hB : 0 < B) :
    ∃ δ > 0, μ {f : C(I × I, ℝ) | ∃ x y : I × I, dist x y ≤ δ ∧ B < |f x - f y|} ≤ b := by
  have htight : IsTightMeasureSet ({μ} : Set (Measure C(I × I, ℝ))) :=
    isTightMeasureSet_singleton
  obtain ⟨K, hK, hKμ⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight b hb
  obtain ⟨δ, hδ, hmod⟩ := exists_modulus_of_isCompact_continuousMap hK hB
  refine ⟨δ, hδ, ?_⟩
  have hsub : {f : C(I × I, ℝ) | ∃ x y : I × I, dist x y ≤ δ ∧ B < |f x - f y|} ⊆ Kᶜ := by
    intro f hf hfK
    obtain ⟨x, y, hxy, hgt⟩ := hf
    have hle := hmod f hfK x y hxy
    linarith
  exact (measure_mono hsub).trans (by simpa using hKμ μ (by simp))

private lemma isOpen_badModulus (δ B : ℝ) :
    IsOpen {f : C(I × I, ℝ) | ∃ x y : I × I, dist x y ≤ δ ∧ B < |f x - f y|} := by
  have hset : {f : C(I × I, ℝ) | ∃ x y : I × I, dist x y ≤ δ ∧ B < |f x - f y|} =
      ⋃ q : {q : (I × I) × (I × I) // dist q.1 q.2 ≤ δ},
        {f : C(I × I, ℝ) | B < |f q.1.1 - f q.1.2|} := by
    ext f
    constructor
    · rintro ⟨x, y, hxy, hB⟩
      exact Set.mem_iUnion.mpr ⟨⟨(x, y), hxy⟩, hB⟩
    · intro hf
      rcases Set.mem_iUnion.mp hf with ⟨q, hq⟩
      exact ⟨q.1.1, q.1.2, q.2, hq⟩
  rw [hset]
  apply isOpen_iUnion
  intro q
  have h1 : Continuous fun f : C(I × I, ℝ) => f q.1.1 :=
    continuous_eval_const (F := C(I × I, ℝ)) q.1.1
  have h2 : Continuous fun f : C(I × I, ℝ) => f q.1.2 :=
    continuous_eval_const (F := C(I × I, ℝ)) q.1.2
  have hcont : Continuous fun f : C(I × I, ℝ) => |f q.1.1 - f q.1.2| := (h1.sub h2).abs
  exact isOpen_lt continuous_const hcont

/-- If the rescaled labels of random labelled trees are tight, so are the rescaled distances. -/
theorem TreeCode.isTightMeasureSet_cornerDist {ρ : ℕ → Measure TreeCode} [∀ j, IsProbabilityMeasure (ρ j)] {M : ℕ → ℕ}
    {r : ℕ → ℝ} (hM : Tendsto M atTop atTop) (hr : Tendsto r atTop atTop) (hsize : ∀ j, ∀ᵐ t ∂ρ j, t.size = M j)
    {d : TreeCode → ℕ → ℕ → ℕ} (hd : ∀ t : TreeCode, 2 ≤ t.size → t.IsCornerDist (d t))
    (hz : IsTightMeasureSet (range fun j =>
      (ρ j).map fun t => gridPath (M j) fun i => (t.label i : ℝ) / √(2 * r j))) :
    IsTightMeasureSet (range fun j =>
      (ρ j).map fun t => gridMatrix (M j) fun i l => (d t i l : ℝ) / √(2 * r j)) := by
  classical
  let Z : ℕ → TreeCode → C(I, ℝ) := fun j t =>
    gridPath (M j) fun i => (t.label i : ℝ) / √(2 * r j)
  let C : ℕ → TreeCode → C(I × I, ℝ) := fun j t =>
    gridMatrix (M j) fun i l => (d t i l : ℝ) / √(2 * r j)
  change IsTightMeasureSet (range fun j => (ρ j).map (C j))
  have hz' : IsTightMeasureSet (range fun j => (ρ j).map (Z j)) := hz
  have hCmeas (j : ℕ) : Measurable (C j) := by
    intro s _
    exact MeasurableSpace.measurableSet_top
  have hZmeas (j : ℕ) : Measurable (Z j) := by
    intro s _
    exact MeasurableSpace.measurableSet_top
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hε1 : 1 ≤ ε
  · refine ⟨∅, isCompact_empty, ?_⟩
    rintro μ ⟨j, rfl⟩
    rw [Set.compl_empty, measure_univ]
    exact hε1
  · have hεhalf_pos : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    obtain ⟨KZ, hKZ_compact, hKZ_meas⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hz' (ε / 2) hεhalf_pos
    have hmod_exists (p : ℕ) :
        ∃ δ > 0, ∀ f ∈ KZ, ∀ u v : I, dist u v ≤ δ →
          |f u - f v| ≤ 1 / (8 * (p + 1 : ℝ)) :=
      exists_modulus_of_isCompact_continuousMap hKZ_compact (by positivity)
    choose δZ hδZ_pos hδZ_mod using hmod_exists
    have hJ_exists (p : ℕ) :
        ∃ N, ∀ j ≥ N, 2 ≤ M j ∧ 0 < r j ∧ 8 * (p + 1 : ℝ) ≤ √(2 * r j) ∧
          (2 : ℝ) / (M j : ℝ) ≤ δZ p / 2 := by
      have hMreal : Tendsto (fun j => (M j : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hM
      have hM2 : ∀ᶠ j in atTop, 2 ≤ M j :=
        (hMreal.eventually (eventually_ge_atTop (2 : ℝ))).mono (fun j hj => by exact_mod_cast hj)
      have hrpos : ∀ᶠ j in atTop, 0 < r j :=
        hr.eventually (eventually_gt_atTop (0 : ℝ))
      have hM4 : ∀ᶠ j in atTop, (2 : ℝ) / (M j : ℝ) ≤ δZ p / 2 := by
        have hinv : Tendsto (fun j => ((M j : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hMreal
        have hsmall : Tendsto (fun j => (2 : ℝ) / (M j : ℝ)) atTop (𝓝 0) := by
          have h := hinv.const_mul (2 : ℝ)
          simpa [div_eq_mul_inv] using h
        exact hsmall.eventually (eventually_le_nhds (half_pos (hδZ_pos p)))
      have hrsc : ∀ᶠ j in atTop, 8 * (p + 1 : ℝ) ≤ √(2 * r j) := by
        have h2r : Tendsto (fun j => 2 * r j) atTop atTop :=
          Tendsto.const_mul_atTop (show (0 : ℝ) < 2 by norm_num) hr
        have hsqrt : Tendsto (fun j => √(2 * r j)) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp h2r
        exact hsqrt.eventually (eventually_ge_atTop (8 * (p + 1 : ℝ)))
      have hall : ∀ᶠ j in atTop, 2 ≤ M j ∧ 0 < r j ∧
          8 * (p + 1 : ℝ) ≤ √(2 * r j) ∧ (2 : ℝ) / (M j : ℝ) ≤ δZ p / 2 :=
        hM2.and (hrpos.and (hrsc.and hM4))
      exact eventually_atTop.mp hall
    choose J hJ using hJ_exists
    obtain ⟨b, hb, hbsum⟩ :=
      ENNReal.exists_pos_sum_of_countable' hεhalf_pos.ne' ℕ
    have hδpj_exists (p j : ℕ) :
        ∃ δ > 0, ((ρ j).map (C j)) {f : C(I × I, ℝ) | ∃ x y : I × I,
          dist x y ≤ δ ∧ 1 / (p + 1 : ℝ) < |f x - f y|} ≤ b p :=
      exists_modulus_scale_of_probabilityMeasure (μ := (ρ j).map (C j)) (hb p)
        (B := 1 / (p + 1 : ℝ)) (by positivity)
    choose δpj hδpj_pos hδpj_mod using hδpj_exists
    let scale : ℕ → ℕ → ℝ := fun p j => if j < J p then δpj p j else δZ p / 2
    have hscale_pos (p j : ℕ) : 0 < scale p j := by
      unfold scale
      split_ifs with h
      · exact hδpj_pos p j
      · exact half_pos (hδZ_pos p)
    let δ' : ℕ → ℝ := fun p =>
      (Finset.range (J p + 1)).inf'
        (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero (J p))) (scale p)
    have hδ'_pos (p : ℕ) : 0 < δ' p := by
      dsimp only [δ']
      rw [Finset.lt_inf'_iff]
      intro j _
      exact hscale_pos p j
    have hδ'_le_half (p : ℕ) : δ' p ≤ δZ p / 2 := by
      have hmem : J p ∈ Finset.range (J p + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_self _)
      have hle := Finset.inf'_le (scale p) hmem
      simpa [scale] using hle
    have hδ'_le_small (p j : ℕ) (hj : j < J p) : δ' p ≤ δpj p j := by
      have hmem : j ∈ Finset.range (J p + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_lt hj)
      have hle := Finset.inf'_le (scale p) hmem
      simpa [scale, hj] using hle
    obtain ⟨Kbig, hKbig_compact, hKbig_contains⟩ :=
      exists_isCompact_anchored_moduli δ' hδ'_pos
    have hlarge (j : ℕ) (hj : J 0 ≤ j) : ((ρ j).map (C j)) Kbigᶜ ≤ ε := by
      have hJ0 := hJ 0 j hj
      have hM2j : 2 ≤ M j := hJ0.1
      have hrj : 0 < r j := hJ0.2.1
      have hM0j : 0 < M j := by omega
      let badMod : ℕ → Set C(I × I, ℝ) := fun p =>
        {f | ∃ x y : I × I, dist x y ≤ δpj p j ∧ 1 / (p + 1 : ℝ) < |f x - f y|}
      have hbadMod_meas (p : ℕ) : MeasurableSet (badMod p) :=
        (isOpen_badModulus (δpj p j) (1 / (p + 1 : ℝ))).measurableSet
      have hbadMod_bound (p : ℕ) : ρ j (C j ⁻¹' badMod p) ≤ b p := by
        rw [← Measure.map_apply (hCmeas j) (hbadMod_meas p)]
        exact hδpj_mod p j
      let bad : Set TreeCode := (Z j ⁻¹' KZᶜ) ∪
        ({t | t.size ≠ M j} ∪ ⋃ p : ℕ, if j < J p then C j ⁻¹' badMod p else ∅)
      have hsub : C j ⁻¹' Kbigᶜ ⊆ bad := by
        intro t ht
        rw [Set.mem_preimage, Set.mem_compl_iff] at ht
        by_cases hZ : Z j t ∈ KZ
        · by_cases hsz : t.size = M j
          · by_cases hU : ∃ p, j < J p ∧ C j t ∈ badMod p
            · rcases hU with ⟨p, hjp, hp⟩
              apply Set.mem_union_right
              apply Set.mem_union_right
              rw [Set.mem_iUnion]
              refine ⟨p, ?_⟩
              simpa [hjp] using (Set.mem_preimage.mpr hp : t ∈ C j ⁻¹' badMod p)
            · exfalso
              apply ht
              apply hKbig_contains
              · exact gridMatrix_cornerDist_apply_zero hM0j
                  (hd t (by rw [hsz]; exact hM2j)) hrj
              · intro p x y hxy
                rcases x with ⟨s, u⟩
                rcases y with ⟨s', u'⟩
                by_cases hjp : j < J p
                · have hnotbad : C j t ∉ badMod p := fun hmem => hU ⟨p, hjp, hmem⟩
                  have hle : dist (s, u) (s', u') ≤ δpj p j :=
                    hxy.trans (hδ'_le_small p j hjp)
                  by_contra hgt
                  exact hnotbad ⟨(s, u), (s', u'), hle, not_le.mp hgt⟩
                · have hjJp : J p ≤ j := le_of_not_gt hjp
                  have hJp := hJ p j hjJp
                  have hcd : t.IsCornerDist (d t) := hd t (by rw [hsz]; exact hM2j)
                  have hZgrid : ∀ i (hi : i ≤ M j),
                      Z j t (treeCodeGridTime (M j) i hM0j hi) = (t.label i : ℝ) / √(2 * r j) := by
                    intro i hi
                    exact gridPath_div hM0j (fun i => (t.label i : ℝ) / √(2 * r j))
                      (treeCodeGridTime (M j) i hM0j hi) rfl
                  have hosc : ∀ u v : I, |(u : ℝ) - (v : ℝ)| ≤ δZ p →
                      |Z j t u - Z j t v| ≤ 1 / (8 * (p + 1 : ℝ)) := by
                    intro u v huv
                    apply hδZ_mod p (Z j t) hZ
                    simpa [Subtype.dist_eq, Real.dist_eq] using huv
                  have hlarge_mod := gridMatrix_sub_le_of_cornerDist hM0j hM2j hsz hcd hrj
                    hZgrid (hδZ_pos p) (by positivity) hosc hJp.2.2.2
                    (hxy.trans (hδ'_le_half p))
                  have hsc_ge : 8 * (p + 1 : ℝ) ≤ √(2 * r j) := hJp.2.2.1
                  have hp1 : ((p : ℝ) + 1) ≠ 0 := by positivity
                  have hη_eq : 4 * (1 / (8 * (p + 1 : ℝ))) = 1 / (2 * (p + 1 : ℝ)) := by
                    field_simp [hp1]
                    ring
                  have hsc_le : 4 / √(2 * r j) ≤ 1 / (2 * (p + 1 : ℝ)) := by
                    have hinv := one_div_le_one_div_of_le
                      (show (0 : ℝ) < 8 * (p + 1 : ℝ) by positivity) hsc_ge
                    calc
                      4 / √(2 * r j) = 4 * (1 / √(2 * r j)) := by ring
                      _ ≤ 4 * (1 / (8 * (p + 1 : ℝ))) :=
                          mul_le_mul_of_nonneg_left hinv (by norm_num)
                      _ = 1 / (2 * (p + 1 : ℝ)) := hη_eq
                  have hsum : 4 * (1 / (8 * (p + 1 : ℝ))) + 4 / √(2 * r j) ≤
                      1 / (p + 1 : ℝ) := by
                    calc
                      4 * (1 / (8 * (p + 1 : ℝ))) + 4 / √(2 * r j)
                          ≤ 1 / (2 * (p + 1 : ℝ)) + 1 / (2 * (p + 1 : ℝ)) := by
                            rw [hη_eq]
                            exact add_le_add le_rfl hsc_le
                      _ = 1 / (p + 1 : ℝ) := by
                            field_simp [hp1]
                            ring
                  exact hlarge_mod.trans hsum
          · apply Set.mem_union_right
            apply Set.mem_union_left
            exact hsz
        · apply Set.mem_union_left
          have hZc : Z j t ∈ KZᶜ := by simpa [Set.mem_compl_iff] using hZ
          exact Set.mem_preimage.mpr hZc
      have hZbad : ρ j (Z j ⁻¹' KZᶜ) ≤ ε / 2 := by
        rw [← Measure.map_apply (hZmeas j) hKZ_compact.isClosed.measurableSet.compl]
        exact hKZ_meas ((ρ j).map (Z j)) ⟨j, rfl⟩
      have hsize0 : ρ j {t | t.size ≠ M j} = 0 := by
        simpa [ne_eq] using (ae_iff.mp (hsize j))
      have hunion : ρ j (⋃ p : ℕ, if j < J p then C j ⁻¹' badMod p else ∅) ≤
          ∑' p, b p := by
        calc
          ρ j (⋃ p : ℕ, if j < J p then C j ⁻¹' badMod p else ∅)
              ≤ ∑' p, ρ j (if j < J p then C j ⁻¹' badMod p else ∅) :=
                measure_iUnion_le _
          _ ≤ ∑' p, b p := ENNReal.tsum_le_tsum fun p => by
                by_cases hjp : j < J p
                · simpa [hjp] using hbadMod_bound p
                · simp [hjp]
      calc
        ((ρ j).map (C j)) Kbigᶜ = ρ j (C j ⁻¹' Kbigᶜ) :=
          Measure.map_apply (hCmeas j) hKbig_compact.isClosed.measurableSet.compl
        _ ≤ ρ j bad := measure_mono hsub
        _ ≤ ρ j (Z j ⁻¹' KZᶜ) +
            ρ j ({t | t.size ≠ M j} ∪
              ⋃ p : ℕ, if j < J p then C j ⁻¹' badMod p else ∅) :=
          measure_union_le _ _
        _ ≤ ρ j (Z j ⁻¹' KZᶜ) +
            (ρ j {t | t.size ≠ M j} +
              ρ j (⋃ p : ℕ, if j < J p then C j ⁻¹' badMod p else ∅)) := by
          gcongr
          exact measure_union_le _ _
        _ ≤ ε / 2 + (0 + ∑' p, b p) := by
          have hinner : ρ j {t | t.size ≠ M j} +
              ρ j (⋃ p : ℕ, if j < J p then C j ⁻¹' badMod p else ∅) ≤
                0 + ∑' p, b p := by
            simpa [hsize0] using hunion
          exact add_le_add hZbad hinner
        _ ≤ ε / 2 + ε / 2 := by
          gcongr
          simpa using (le_of_lt hbsum : ∑' p, b p ≤ ε / 2)
        _ = ε := ENNReal.add_halves ε
    have hKsmall_exists (j : ℕ) :
        ∃ K : Set C(I × I, ℝ), IsCompact K ∧ ((ρ j).map (C j)) Kᶜ ≤ ε / 2 := by
      have htight := isTightMeasureSet_singleton (μ := (ρ j).map (C j))
      obtain ⟨K, hK, hKμ⟩ :=
        isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight (ε / 2) hεhalf_pos
      exact ⟨K, hK, by simpa using hKμ ((ρ j).map (C j)) (Set.mem_singleton _)⟩
    choose Ksmall hKsmall_compact hKsmall_meas using hKsmall_exists
    let Ktotal : Set C(I × I, ℝ) :=
      Kbig ∪ (⋃ j ∈ Finset.range (J 0), Ksmall j)
    have hKtotal_compact : IsCompact Ktotal := by
      apply hKbig_compact.union
      exact Finset.isCompact_biUnion (Finset.range (J 0)) (fun j _ => hKsmall_compact j)
    refine ⟨Ktotal, hKtotal_compact, ?_⟩
    rintro μ ⟨j, rfl⟩
    by_cases hj : j < J 0
    · have hsubK : Ktotalᶜ ⊆ (Ksmall j)ᶜ := by
        intro f hf hmem
        apply hf
        apply Set.mem_union_right
        rw [Set.mem_iUnion₂]
        exact ⟨j, Finset.mem_range.mpr hj, hmem⟩
      calc
        ((ρ j).map (C j)) Ktotalᶜ ≤ ((ρ j).map (C j)) (Ksmall j)ᶜ := measure_mono hsubK
        _ ≤ ε / 2 := hKsmall_meas j
        _ ≤ ε := ENNReal.half_le_self
    · have hjge : J 0 ≤ j := le_of_not_gt hj
      have hsubK : Ktotalᶜ ⊆ Kbigᶜ := by
        intro f hf hmem
        apply hf
        exact Set.mem_union_left _ hmem
      exact (measure_mono hsubK).trans (hlarge j hjge)

end LevyMaps
