module

public import LevyMaps.Proofs.Levy.Maximal
public import LevyMaps.Proofs.Levy.ExponentGrowth

/-! # Partitions of the time interval with small oscillation of the Lévy process -/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod Set
open Filter Topology ProbabilityTheory
open scoped NNReal BigOperators

/-! ## Finite grid exit times -/

private lemma sum_range_sub_eq {f : ℕ → ℝ} (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      ring

private def gridSum (z : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ l ∈ Finset.range k, z l

private noncomputable def gridNext (z : ℕ → ℝ) (N : ℕ) (r : ℝ) (k : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, k < i ∧ i ≤ N ∧ r < |gridSum z i - gridSum z k| then Nat.find h else N + 1

private noncomputable def gridTau (z : ℕ → ℝ) (N : ℕ) (r : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
      if gridTau z N r j < N then gridNext z N r (gridTau z N r j) else gridTau z N r j

private noncomputable def gridCount (z : ℕ → ℝ) (N : ℕ) (r : ℝ) : ℕ :=
  ∑ j ∈ Finset.range N, if gridTau z N r j < N then 1 else 0

private noncomputable def gridBreak (z : ℕ → ℝ) (N : ℕ) (r : ℝ) (i : ℕ) : ℕ :=
  min (gridTau z N r i) N

private noncomputable def gridVal {b : ℝ} (g : D b ℝ) (hb0 : 0 ≤ b) (δ : ℝ) (hδ : 0 ≤ δ)
    (i : ℕ) : ℝ :=
  g ⟨min ((i : ℝ) * δ) b, le_min (mul_nonneg (Nat.cast_nonneg i) hδ) hb0, min_le_right _ _⟩

private noncomputable def gridZ {b : ℝ} (g : D b ℝ) (hb0 : 0 ≤ b) (δ : ℝ) (hδ : 0 ≤ δ) :
    ℕ → ℝ :=
  fun i => gridVal g hb0 δ hδ (i + 1) - gridVal g hb0 δ hδ i

private lemma gridTau_zero (z : ℕ → ℝ) (N : ℕ) (r : ℝ) : gridTau z N r 0 = 0 := rfl

private lemma gridTau_succ_of_lt {z : ℕ → ℝ} {N : ℕ} {r : ℝ} {j : ℕ}
    (h : gridTau z N r j < N) :
    gridTau z N r (j + 1) = gridNext z N r (gridTau z N r j) := by
  simp only [gridTau, h, ite_true]

private lemma gridTau_succ_of_ge {z : ℕ → ℝ} {N : ℕ} {r : ℝ} {j : ℕ}
    (h : N ≤ gridTau z N r j) :
    gridTau z N r (j + 1) = gridTau z N r j := by
  simp only [gridTau, not_lt.mpr h, ite_false]

private lemma gridNext_gt {z : ℕ → ℝ} {N : ℕ} {r : ℝ} {k : ℕ} (hk : k < N) :
    k < gridNext z N r k := by
  unfold gridNext
  by_cases h : ∃ i, k < i ∧ i ≤ N ∧ r < |gridSum z i - gridSum z k|
  · rw [dite_eq_left h]
    exact (Nat.find_spec h).1
  · rw [dite_eq_right h]
    omega

private lemma gridTau_succ_gt {z : ℕ → ℝ} {N : ℕ} {r : ℝ} {j : ℕ}
    (h : gridTau z N r j < N) : gridTau z N r j < gridTau z N r (j + 1) := by
  rw [gridTau_succ_of_lt h]
  exact gridNext_gt h

private lemma gridTau_le_succ (z : ℕ → ℝ) (N : ℕ) (r : ℝ) (j : ℕ) :
    gridTau z N r j ≤ gridTau z N r (j + 1) := by
  by_cases h : gridTau z N r j < N
  · exact (gridTau_succ_gt h).le
  · rw [gridTau_succ_of_ge (le_of_not_gt h)]

private lemma gridTau_mono (z : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    Monotone (gridTau z N r) :=
  monotone_nat_of_le_succ (gridTau_le_succ z N r)

private lemma gridTau_lt_of_succ_lt {z : ℕ → ℝ} {N : ℕ} {r : ℝ} {j : ℕ}
    (h : gridTau z N r (j + 1) < N) : gridTau z N r j < N := by
  by_contra hge
  rw [gridTau_succ_of_ge (le_of_not_gt hge)] at h
  exact hge h

private lemma gridTau_lt_le (z : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    ∀ j, gridTau z N r j < N → j ≤ gridTau z N r j := by
  intro j
  induction j with
  | zero => intro _; simp [gridTau_zero]
  | succ j ih =>
      intro h
      have hprev := gridTau_lt_of_succ_lt (z := z) (N := N) (r := r) h
      have hgt := gridTau_succ_gt (z := z) (N := N) (r := r) hprev
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hprev) hgt)

private lemma gridTau_N_ge (z : ℕ → ℝ) (N : ℕ) (r : ℝ) : N ≤ gridTau z N r N := by
  by_contra h
  have hlt : gridTau z N r N < N := lt_of_not_ge h
  exact not_le_of_gt hlt (gridTau_lt_le z N r N hlt)

private lemma sum_ite_one_le (p : ℕ → Prop) [DecidablePred p] :
    ∀ N, (∑ j ∈ Finset.range N, if p j then 1 else 0) ≤ N := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases hp : p N
      · rw [ite_eq_left hp]
        omega
      · rw [ite_eq_right hp]
        omega

private lemma sum_ite_one_iff_of_downward {p : ℕ → Prop} [DecidablePred p]
    (hdown : ∀ j, p (j + 1) → p j) :
    ∀ N, ∀ j, j < N → (p j ↔
      j < (∑ k ∈ Finset.range N, if p k then 1 else 0)) := by
  intro N
  induction N with
  | zero =>
      intro j hj
      omega
  | succ N ih =>
      intro j hj
      by_cases hN : p N
      · have hall : ∀ k, k ≤ N → p k := by
          have hreach : ∀ d, d ≤ N → p (N - d) := by
            intro d hd
            induction d with
            | zero => simpa using hN
            | succ d ihd =>
                have hdN : d < N := by omega
                have hprev : p (N - d) := ihd (by omega)
                have hsub : N - (d + 1) + 1 = N - d := by omega
                have := hdown (N - (d + 1)) (by simpa [hsub] using hprev)
                simpa [show N - (d + 1) + 1 = N - d by omega] using this
          intro k hk
          have := hreach (N - k) (by omega)
          simpa [Nat.sub_sub_self hk] using this
        have hsumN : (∑ k ∈ Finset.range N, if p k then 1 else 0) = N := by
          calc
            (∑ k ∈ Finset.range N, if p k then 1 else 0)
                = ∑ _k ∈ Finset.range N, (1 : ℕ) := by
                  apply Finset.sum_congr rfl
                  intro k hk
                  simp [hall k (Finset.mem_range.mp hk).le]
            _ = N := by simp
        rw [Finset.sum_range_succ, ite_eq_left hN, hsumN]
        constructor
        · intro _
          omega
        · intro _
          exact hall j (by omega)
      · have hsum : (∑ k ∈ Finset.range (N + 1), if p k then 1 else 0) =
            ∑ k ∈ Finset.range N, if p k then 1 else 0 := by
          rw [Finset.sum_range_succ, ite_eq_right hN, add_zero]
        rw [hsum]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | rfl
        · exact ih j hjlt
        · constructor
          · intro hpj
            exact (hN hpj).elim
          · intro hlt
            have hle := sum_ite_one_le p j
            omega

private lemma gridCount_le_N (z : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    gridCount z N r ≤ N :=
  sum_ite_one_le (fun j => gridTau z N r j < N) N

private lemma gridCount_lt_iff (z : ℕ → ℝ) (N : ℕ) (r : ℝ) {j : ℕ} (hj : j < N) :
    gridTau z N r j < N ↔ j < gridCount z N r := by
  have h := sum_ite_one_iff_of_downward (p := fun k => gridTau z N r k < N)
    (fun k h => gridTau_lt_of_succ_lt (z := z) (N := N) (r := r) h) N j
  exact h hj

private lemma gridBreak_mono (z : ℕ → ℝ) (N : ℕ) (r : ℝ) :
    Monotone (gridBreak z N r) := by
  intro i j hij
  exact min_le_min (gridTau_mono z N r hij) le_rfl

private lemma gridBreak_zero (z : ℕ → ℝ) (N : ℕ) (r : ℝ) : gridBreak z N r 0 = 0 := by
  simp [gridBreak, gridTau_zero]

private lemma gridBreak_eq_N_of_count_le {z : ℕ → ℝ} {N : ℕ} {r : ℝ} {m : ℕ}
    (hm : gridCount z N r ≤ m) : gridBreak z N r m = N := by
  have hge : N ≤ gridTau z N r m := by
    by_contra h
    have hlt : gridTau z N r m < N := lt_of_not_ge h
    have hmN : m < N := lt_of_le_of_lt (gridTau_lt_le z N r m hlt) hlt
    have hjm : m < gridCount z N r := (gridCount_lt_iff z N r hmN).mp hlt
    omega
  exact min_eq_right hge

private lemma gridSum_gridZ {b δ : ℝ} (g : D b ℝ) (hb0 : 0 ≤ b) (hδ : 0 ≤ δ) (n : ℕ) :
    gridSum (gridZ g hb0 δ hδ) n = gridVal g hb0 δ hδ n - gridVal g hb0 δ hδ 0 := by
  unfold gridSum gridZ
  exact sum_range_sub_eq n

private lemma gridVal_eq {b δ : ℝ} (g : D b ℝ) (hb0 : 0 ≤ b) (hδ : 0 ≤ δ)
    {N : ℕ} (_hNpos : 0 < N) (hN : (N : ℝ) * δ = b) {i : ℕ} (hi : i ≤ N) :
    gridVal g hb0 δ hδ i =
      g ⟨(i : ℝ) * δ, mul_nonneg (Nat.cast_nonneg i) hδ, by
        rw [← hN]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ⟩ := by
  unfold gridVal
  have hmin : min ((i : ℝ) * δ) b = (i : ℝ) * δ := by
    apply min_eq_left
    rw [← hN]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ
  simp only [hmin]

private lemma gridTau_bound {z : ℕ → ℝ} {N : ℕ} {r : ℝ} {j : ℕ} (hr : 0 ≤ r)
    (hj : gridTau z N r j < N) :
    ∀ m, gridTau z N r j ≤ m → m < gridTau z N r (j + 1) → m ≤ N →
      |gridSum z m - gridSum z (gridTau z N r j)| ≤ r := by
  intro m hkm hmlt hmN
  rcases lt_or_eq_of_le hkm with hlt | rfl
  · apply le_of_not_gt
    intro hgt
    have hex : ∃ i, gridTau z N r j < i ∧ i ≤ N ∧
        r < |gridSum z i - gridSum z (gridTau z N r j)| :=
      ⟨m, hlt, hmN, hgt⟩
    have hnext : gridTau z N r (j + 1) = gridNext z N r (gridTau z N r j) :=
      gridTau_succ_of_lt hj
    have hltfind : m < gridNext z N r (gridTau z N r j) := by
      rwa [← hnext]
    unfold gridNext at hltfind
    rw [dite_eq_left hex] at hltfind
    have hle : Nat.find hex ≤ m := Nat.find_min' hex ⟨hlt, hmN, hgt⟩
    omega
  · simp [hr]

private lemma gridTau_pair_bound {z : ℕ → ℝ} {N : ℕ} {r : ℝ} {j p q : ℕ} (hr : 0 ≤ r)
    (hj : gridTau z N r j < N) (hpj : gridTau z N r j ≤ p)
    (hpl : p < gridTau z N r (j + 1)) (hpN : p ≤ N)
    (hqj : gridTau z N r j ≤ q) (hql : q < gridTau z N r (j + 1)) (hqN : q ≤ N) :
    |gridSum z p - gridSum z q| ≤ 2 * r := by
  have hp := gridTau_bound (z := z) (N := N) (r := r) (j := j) hr hj p hpj hpl hpN
  have hq := gridTau_bound (z := z) (N := N) (r := r) (j := j) hr hj q hqj hql hqN
  have heq : gridSum z p - gridSum z q =
      (gridSum z p - gridSum z (gridTau z N r j)) -
        (gridSum z q - gridSum z (gridTau z N r j)) := by ring
  rw [heq]
  calc
    |(gridSum z p - gridSum z (gridTau z N r j)) -
        (gridSum z q - gridSum z (gridTau z N r j))|
        ≤ |gridSum z p - gridSum z (gridTau z N r j)| +
            |gridSum z q - gridSum z (gridTau z N r j)| := abs_sub _ _
    _ ≤ 2 * r := by linarith

private lemma gridVal_pair_bound {b δ : ℝ} (g : D b ℝ) (hb0 : 0 ≤ b) (hδ : 0 ≤ δ)
    {N : ℕ} (r : ℝ) (hr : 0 ≤ r)
    {i p q : ℕ} (hpN : p ≤ N) (hqN : q ≤ N)
    (hp : gridBreak (gridZ g hb0 δ hδ) N r i ≤ p)
    (hpl : p < gridBreak (gridZ g hb0 δ hδ) N r (i + 1))
    (hq : gridBreak (gridZ g hb0 δ hδ) N r i ≤ q)
    (hql : q < gridBreak (gridZ g hb0 δ hδ) N r (i + 1)) :
    |gridVal g hb0 δ hδ p - gridVal g hb0 δ hδ q| ≤ 2 * r := by
  have hpNlt : p < N := lt_of_lt_of_le hpl (min_le_right _ _)
  have hqNlt : q < N := lt_of_lt_of_le hql (min_le_right _ _)
  have hji : gridTau (gridZ g hb0 δ hδ) N r i < N := by
    by_contra hge
    have hb : gridBreak (gridZ g hb0 δ hδ) N r i = N := min_eq_right (le_of_not_gt hge)
    rw [hb] at hp
    omega
  have hpj : gridTau (gridZ g hb0 δ hδ) N r i ≤ p := by
    have hp' := hp
    rw [gridBreak, min_eq_left hji.le] at hp'
    exact hp'
  have hqj : gridTau (gridZ g hb0 δ hδ) N r i ≤ q := by
    have hq' := hq
    rw [gridBreak, min_eq_left hji.le] at hq'
    exact hq'
  have hpl' : p < gridTau (gridZ g hb0 δ hδ) N r (i + 1) :=
    lt_of_lt_of_le hpl (min_le_left _ _)
  have hql' : q < gridTau (gridZ g hb0 δ hδ) N r (i + 1) :=
    lt_of_lt_of_le hql (min_le_left _ _)
  have hbound := gridTau_pair_bound (z := gridZ g hb0 δ hδ) (N := N) (r := r) (j := i) hr hji
    hpj hpl' hpN hqj hql' hqN
  have hgp : gridSum (gridZ g hb0 δ hδ) p =
      gridVal g hb0 δ hδ p - gridVal g hb0 δ hδ 0 := gridSum_gridZ g hb0 hδ p
  have hgq : gridSum (gridZ g hb0 δ hδ) q =
      gridVal g hb0 δ hδ q - gridVal g hb0 δ hδ 0 := gridSum_gridZ g hb0 hδ q
  rw [hgp, hgq] at hbound
  simpa only [sub_sub_sub_cancel_right] using hbound

private lemma gridNext_le_N_add_one (z : ℕ → ℝ) (N : ℕ) (r : ℝ) (k : ℕ) :
    gridNext z N r k ≤ N + 1 := by
  classical
  unfold gridNext
  by_cases h : ∃ i, k < i ∧ i ≤ N ∧ r < |gridSum z i - gridSum z k|
  · rw [dite_eq_left h]
    exact (Nat.find_spec h).2.1.trans (Nat.le_succ N)
  · rw [dite_eq_right h]

private lemma gridNext_eq_of_lt {z : ℕ → ℝ} {N : ℕ} {r : ℝ} {k i : ℕ} (hki : k < i) (hiN : i ≤ N) :
    gridNext z N r k = i ↔
      r < |gridSum z i - gridSum z k| ∧
        ∀ l, k < l → l < i → ¬ r < |gridSum z l - gridSum z k| := by
  classical
  unfold gridNext
  by_cases hex : ∃ l, k < l ∧ l ≤ N ∧ r < |gridSum z l - gridSum z k|
  · rw [dite_eq_left hex]
    rw [Nat.find_eq_iff hex]
    constructor
    · rintro ⟨hpi, hno⟩
      exact ⟨hpi.2.2, fun l hkl hli hgt => hno l hli ⟨hkl, by omega, hgt⟩⟩
    · rintro ⟨hwi, hno⟩
      refine ⟨⟨hki, hiN, hwi⟩, ?_⟩
      intro l hli hpl
      exact hno l hpl.1 hli hpl.2.2
  · rw [dite_eq_right hex]
    have hnoti : N + 1 ≠ i := by omega
    have hnowit : ¬ r < |gridSum z i - gridSum z k| := by
      intro hgt
      exact hex ⟨i, hki, hiN, hgt⟩
    constructor
    · intro h; exact (hnoti h).elim
    · intro h; exact (hnowit h.1).elim

private lemma gridNext_eq_N_add_one {z : ℕ → ℝ} {N : ℕ} {r : ℝ} {k : ℕ} :
    gridNext z N r k = N + 1 ↔
      ∀ l, k < l → l ≤ N → ¬ r < |gridSum z l - gridSum z k| := by
  classical
  unfold gridNext
  by_cases hex : ∃ l, k < l ∧ l ≤ N ∧ r < |gridSum z l - gridSum z k|
  · rw [dite_eq_left hex]
    have hle : Nat.find hex ≤ N := (Nat.find_spec hex).2.1
    have hne : Nat.find hex ≠ N + 1 := by omega
    constructor
    · intro h; exact (hne h).elim
    · intro hno
      have hspec := Nat.find_spec hex
      exact (hno (Nat.find hex) hspec.1 hspec.2.1 hspec.2.2).elim
  · rw [dite_eq_right hex]
    constructor
    · intro _ l hkl hlN hgt
      exact hex ⟨l, hkl, hlN, hgt⟩
    · intro _
      rfl

private lemma gridSum_eq_of_agree {z z' : ℕ → ℝ} {i l : ℕ} (hl : l ≤ i)
    (hagree : ∀ k < i, z k = z' k) : gridSum z l = gridSum z' l := by
  unfold gridSum
  apply Finset.sum_congr rfl
  intro k hk
  exact hagree k (lt_of_lt_of_le (Finset.mem_range.mp hk) hl)

private lemma gridNext_eq_of_agree {z z' : ℕ → ℝ} {N : ℕ} {r : ℝ} {k i : ℕ}
    (hiN : i ≤ N) (hki : k < i) (hnext : gridNext z N r k = i)
    (hagree : ∀ l < i, z l = z' l) : gridNext z' N r k = i := by
  rw [gridNext_eq_of_lt hki hiN] at hnext ⊢
  refine ⟨?_, ?_⟩
  · have hsi := gridSum_eq_of_agree (z := z) (z' := z') (i := i) (l := i) le_rfl hagree
    have hsk := gridSum_eq_of_agree (z := z) (z' := z') (i := i) (l := k) hki.le hagree
    simpa only [hsi, hsk] using hnext.1
  · intro l hkl hli hgt
    have hsl := gridSum_eq_of_agree (z := z) (z' := z') (i := i) (l := l) hli.le hagree
    have hsk := gridSum_eq_of_agree (z := z) (z' := z') (i := i) (l := k) hki.le hagree
    have hgt' : r < |gridSum z l - gridSum z k| := by
      simpa only [hsl, hsk] using hgt
    exact hnext.2 l hkl hli hgt'

private lemma gridTau_eq_of_agree {z z' : ℕ → ℝ} {N : ℕ} {r : ℝ} :
    ∀ j i, i ≤ N → gridTau z N r j = i → (∀ l < i, z l = z' l) →
      gridTau z' N r j = i := by
  intro j
  induction j with
  | zero =>
      intro i _ hi _
      rw [← hi]
      rfl
  | succ j ih =>
      intro i hiN htau hagree
      by_cases hjN : gridTau z N r j < N
      · let k := gridTau z N r j
        have hklt : k < N := hjN
        have hnext : gridTau z N r (j + 1) = gridNext z N r k := gridTau_succ_of_lt hjN
        have hnexti : gridNext z N r k = i := by rw [← hnext]; exact htau
        have hki : k < i := by
          have := gridNext_gt (z := z) (N := N) (r := r) hklt
          rw [hnexti] at this
          exact this
        have hkEq : gridTau z' N r j = k := ih k hklt.le rfl
          (fun l hl => hagree l (lt_trans hl hki))
        have hnext' : gridNext z' N r k = i :=
          gridNext_eq_of_agree (z := z) (z' := z') (N := N) (r := r) (k := k) (i := i)
            hiN hki hnexti hagree
        rw [gridTau_succ_of_lt (z := z') (by rwa [hkEq]), hkEq, hnext']
      · have hge : N ≤ gridTau z N r j := le_of_not_gt hjN
        have htauj : gridTau z N r j = i := by
          rw [gridTau_succ_of_ge hge] at htau
          exact htau
        have hiN' : i = N := le_antisymm hiN (htauj ▸ hge)
        have htauj' : gridTau z' N r j = i := ih i hiN htauj hagree
        rw [gridTau_succ_of_ge (z := z') (by rw [htauj']; exact hiN' ▸ le_rfl)]
        exact htauj'

private lemma measurable_gridSum {Ω : Type*} [MeasurableSpace Ω] {z : ℕ → Ω → ℝ}
    (hz : ∀ l, Measurable (z l)) (k : ℕ) :
    Measurable (fun ω => gridSum (fun l => z l ω) k) := by
  unfold gridSum
  exact Finset.measurable_sum (Finset.range k) (fun l _ => hz l)

private lemma measurableSet_abs_gridSum_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {z : ℕ → Ω → ℝ} (hz : ∀ l, Measurable (z l)) (i k : ℕ) (r : ℝ) :
    MeasurableSet {ω | |gridSum (fun l => z l ω) i - gridSum (fun l => z l ω) k| ≤ r} := by
  have hm : Measurable fun ω =>
      |gridSum (fun l => z l ω) i - gridSum (fun l => z l ω) k| :=
    continuous_abs.measurable.comp
      ((measurable_gridSum hz i).sub (measurable_gridSum hz k))
  exact measurableSet_le hm measurable_const

private lemma measurableSet_lt_abs_gridSum_sub {Ω : Type*} [MeasurableSpace Ω]
    {z : ℕ → Ω → ℝ} (hz : ∀ l, Measurable (z l)) (i k : ℕ) (r : ℝ) :
    MeasurableSet {ω | r < |gridSum (fun l => z l ω) i - gridSum (fun l => z l ω) k|} := by
  have hm : Measurable fun ω =>
      |gridSum (fun l => z l ω) i - gridSum (fun l => z l ω) k| :=
    continuous_abs.measurable.comp
      ((measurable_gridSum hz i).sub (measurable_gridSum hz k))
  exact measurableSet_lt measurable_const hm

private lemma measurableSet_gridNext_eq {Ω : Type*} [MeasurableSpace Ω]
    {z : ℕ → Ω → ℝ} (hz : ∀ l, Measurable (z l)) (N : ℕ) (r : ℝ) {k i : ℕ}
    (hk : k < N) (hi : i ≤ N + 1) :
    MeasurableSet {ω | gridNext (fun l => z l ω) N r k = i} := by
  by_cases hN1 : i = N + 1
  · subst i
    have hset : {ω | gridNext (fun l => z l ω) N r k = N + 1} =
        ⋂ l ∈ Finset.Ico (k + 1) (N + 1),
          {ω | |gridSum (fun j => z j ω) l - gridSum (fun j => z j ω) k| ≤ r} := by
      ext ω
      rw [Set.mem_ofPred_eq, gridNext_eq_N_add_one]
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_Ico]
      constructor
      · intro h l hl
        exact not_lt.mp (h l (by omega) (by omega))
      · intro h l hkl hlN
        exact not_lt_of_ge (h l ⟨by omega, by omega⟩)
    rw [hset]
    exact Finset.measurableSet_biInter _ (fun l _ =>
      measurableSet_abs_gridSum_sub_le hz l k r)
  · have hiN : i ≤ N := by omega
    by_cases hik : i ≤ k
    · have hset : {ω | gridNext (fun l => z l ω) N r k = i} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hgt := gridNext_gt (z := fun l => z l ω) (N := N) (r := r) hk
        omega
      rw [hset]
      exact MeasurableSet.empty
    · have hki : k < i := lt_of_not_ge hik
      have hset : {ω | gridNext (fun l => z l ω) N r k = i} =
          {ω | r < |gridSum (fun l => z l ω) i - gridSum (fun l => z l ω) k|} ∩
            ⋂ l ∈ Finset.Ico (k + 1) i,
              {ω | |gridSum (fun j => z j ω) l - gridSum (fun j => z j ω) k| ≤ r} := by
        ext ω
        rw [Set.mem_ofPred_eq, gridNext_eq_of_lt hki hiN]
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Ico]
        constructor
        · rintro ⟨hwit, hno⟩
          refine ⟨hwit, fun l hl => ?_⟩
          exact not_lt.mp (hno l (by omega) hl.2)
        · rintro ⟨hwit, hno⟩
          refine ⟨hwit, fun l hkl hli => ?_⟩
          exact not_lt_of_ge (hno l ⟨by omega, hli⟩)
      rw [hset]
      exact (measurableSet_lt_abs_gridSum_sub hz i k r).inter
        (Finset.measurableSet_biInter _ (fun l _ =>
          measurableSet_abs_gridSum_sub_le hz l k r))

private lemma measurableSet_gridTau_eq_le {Ω : Type*} [MeasurableSpace Ω]
    {z : ℕ → Ω → ℝ} (hz : ∀ l, Measurable (z l)) (N : ℕ) (r : ℝ) :
    ∀ j, ∀ i, i ≤ N → MeasurableSet {ω | gridTau (fun l => z l ω) N r j = i} := by
  intro j
  induction j with
  | zero =>
      intro i hiN
      by_cases hi : i = 0
      · subst i
        simp [gridTau_zero]
      · have hset : {ω | gridTau (fun l => z l ω) N r 0 = i} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          rw [gridTau_zero] at h
          exact hi h.symm
        rw [hset]
        exact MeasurableSet.empty
  | succ j ih =>
      intro i hiN
      by_cases hiNlt : i < N
      · have hset : {ω | gridTau (fun l => z l ω) N r (j + 1) = i} =
            ⋃ k ∈ Finset.range N,
              ({ω | gridTau (fun l => z l ω) N r j = k} ∩
                {ω | gridNext (fun l => z l ω) N r k = i}) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, Set.mem_inter_iff]
          constructor
          · intro h
            have hlt : gridTau (fun l => z l ω) N r j < N := by
              by_contra hge
              rw [gridTau_succ_of_ge (le_of_not_gt hge)] at h
              omega
            refine ⟨gridTau (fun l => z l ω) N r j, hlt, rfl, ?_⟩
            rw [gridTau_succ_of_lt hlt] at h
            exact h
          · rintro ⟨k, hkN, hk, hnext⟩
            rw [gridTau_succ_of_lt (by rwa [hk]), hk, hnext]
        rw [hset]
        exact Finset.measurableSet_biUnion _ (fun k hk => by
          have hkN : k < N := Finset.mem_range.mp hk
          exact (ih k hkN.le).inter
            (measurableSet_gridNext_eq hz N r hkN (le_trans hiNlt.le (Nat.le_succ N))))
      · have hiEq : i = N := le_antisymm hiN (le_of_not_gt hiNlt)
        subst i
        have hset : {ω | gridTau (fun l => z l ω) N r (j + 1) = N} =
            {ω | gridTau (fun l => z l ω) N r j = N} ∪
              ⋃ k ∈ Finset.range N,
                ({ω | gridTau (fun l => z l ω) N r j = k} ∩
                  {ω | gridNext (fun l => z l ω) N r k = N}) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_range,
            Set.mem_inter_iff]
          constructor
          · intro h
            by_cases hlt : gridTau (fun l => z l ω) N r j < N
            · refine Or.inr ⟨gridTau (fun l => z l ω) N r j, hlt, rfl, ?_⟩
              rw [gridTau_succ_of_lt hlt] at h
              exact h
            · refine Or.inl ?_
              rw [gridTau_succ_of_ge (le_of_not_gt hlt)] at h
              exact h
          · rintro (h | ⟨k, hkN, hk, hnext⟩)
            · have hge : N ≤ gridTau (fun l => z l ω) N r j := by rw [h]
              simpa [h] using gridTau_succ_of_ge hge
            · rw [gridTau_succ_of_lt (by rwa [hk]), hk, hnext]
        rw [hset]
        exact (ih N le_rfl).union
          (Finset.measurableSet_biUnion _ (fun k hk => by
            have hkN : k < N := Finset.mem_range.mp hk
            exact (ih k hkN.le).inter
              (measurableSet_gridNext_eq hz N r hkN (Nat.le_succ N))))

private lemma measurableSet_gridTau_eq_N_add_one {Ω : Type*} [MeasurableSpace Ω]
    {z : ℕ → Ω → ℝ} (hz : ∀ l, Measurable (z l)) (N : ℕ) (r : ℝ) :
    ∀ j, MeasurableSet {ω | gridTau (fun l => z l ω) N r j = N + 1} := by
  intro j
  induction j with
  | zero =>
      have hset : {ω | gridTau (fun l => z l ω) N r 0 = N + 1} = ∅ := by
        ext ω; simp [gridTau_zero]
      rw [hset]
      exact MeasurableSet.empty
  | succ j ih =>
      have hset : {ω | gridTau (fun l => z l ω) N r (j + 1) = N + 1} =
          {ω | gridTau (fun l => z l ω) N r j = N + 1} ∪
            ⋃ k ∈ Finset.range N,
              ({ω | gridTau (fun l => z l ω) N r j = k} ∩
                {ω | gridNext (fun l => z l ω) N r k = N + 1}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_range,
          Set.mem_inter_iff]
        constructor
        · intro h
          by_cases hlt : gridTau (fun l => z l ω) N r j < N
          · refine Or.inr ⟨gridTau (fun l => z l ω) N r j, hlt, rfl, ?_⟩
            rw [gridTau_succ_of_lt hlt] at h
            exact h
          · have hge : N ≤ gridTau (fun l => z l ω) N r j := le_of_not_gt hlt
            rw [gridTau_succ_of_ge hge] at h
            exact Or.inl h
        · rintro (h | ⟨k, hkN, hk, hnext⟩)
          · have hge : N ≤ gridTau (fun l => z l ω) N r j := by omega
            simpa [h] using gridTau_succ_of_ge hge
          · rw [gridTau_succ_of_lt (by rwa [hk]), hk, hnext]
      rw [hset]
      exact ih.union (Finset.measurableSet_biUnion _ (fun k hk => by
        have hkN : k < N := Finset.mem_range.mp hk
        exact (measurableSet_gridTau_eq_le hz N r j k hkN.le).inter
          (measurableSet_gridNext_eq hz N r hkN (le_refl (N + 1)))))

private lemma measurableSet_gridTau_lt {Ω : Type*} [MeasurableSpace Ω]
    {z : ℕ → Ω → ℝ} (hz : ∀ l, Measurable (z l)) (N : ℕ) (r : ℝ) (j : ℕ) :
    MeasurableSet {ω | gridTau (fun l => z l ω) N r j < N} := by
  have hset : {ω | gridTau (fun l => z l ω) N r j < N} =
      ⋃ i ∈ Finset.range N, {ω | gridTau (fun l => z l ω) N r j = i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro h; exact ⟨gridTau (fun l => z l ω) N r j, h, rfl⟩
    · rintro ⟨i, hi, h⟩
      rw [h]
      exact hi
  rw [hset]
  exact Finset.measurableSet_biUnion _ (fun i hi => by
    have hiN : i < N := Finset.mem_range.mp hi
    exact measurableSet_gridTau_eq_le hz N r j i hiN.le)

private lemma isLevyProcess_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (_hT : T.Admissible) (hX : IsLevyProcess T X P) (s : ℝ≥0) :
    IsLevyProcess T (fun ω => DLoc.shift s (X ω)) P := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact DLoc.measurable_shift.comp (measurable_const.prodMk hX.measurable)
  · filter_upwards [hX.start] with ω _hω
    simp [DLoc.eval, DLoc.shift]
  · intro n t ht
    have hmap : Monotone (fun i => s + t i) := by
      intro i j hij
      simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left (ht hij) s
    have h0 := hX.indep n (fun i => s + t i) hmap
    simpa [DLoc.eval, DLoc.shift, sub_sub_sub_cancel_right] using h0
  · intro a b
    have h1 := hX.stationary (s + a) b
    have h2 := hX.stationary s b
    have h12 : IdentDistrib
        (fun ω => DLoc.eval (s + a + b) (X ω) - DLoc.eval (s + a) (X ω))
        (fun ω => DLoc.eval (s + b) (X ω) - DLoc.eval s (X ω)) P P :=
      h1.trans h2.symm
    have hfun1 : (fun ω => DLoc.eval (a + b) (DLoc.shift s (X ω)) -
          DLoc.eval a (DLoc.shift s (X ω))) =
        (fun ω => DLoc.eval (s + a + b) (X ω) - DLoc.eval (s + a) (X ω)) := by
      funext ω
      simp [DLoc.eval, DLoc.shift, add_assoc]
    have hfun2 : (fun ω => DLoc.eval b (DLoc.shift s (X ω))) =
        (fun ω => DLoc.eval (s + b) (X ω) - DLoc.eval s (X ω)) := by
      funext ω
      simp [DLoc.eval, DLoc.shift]
    rw [hfun1, hfun2]
    exact h12
  · intro l hl
    have hstat : IdentDistrib
        (fun ω => DLoc.eval (s + 1) (X ω) - DLoc.eval s (X ω))
        (fun ω => DLoc.eval 1 (X ω)) P P := hX.stationary s 1
    have hexp := hstat.comp (u := fun x : ℝ => Real.exp (-l * x)) (by fun_prop)
    have hYexp : IdentDistrib
        (fun ω => Real.exp (-l * DLoc.eval 1 (DLoc.shift s (X ω))))
        (fun ω => Real.exp (-l * DLoc.eval 1 (X ω))) P P := by
      simpa only [Function.comp_def, DLoc.eval, DLoc.shift] using hexp
    have hint := hX.laplace l hl
    constructor
    · exact hYexp.integrable_iff.mpr hint.1
    · rw [hYexp.integral_eq]
      exact hint.2

private lemma measureReal_le_of_measure_le_ofReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Set Ω} {A : ℝ} (hA0 : 0 ≤ A) (h : P s ≤ ENNReal.ofReal A) :
    P.real s ≤ A := by
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hA0)

private lemma measurableSet_noExit_levy {Ω : Type*} [MeasurableSpace Ω] {X : Ω → DLoc}
    (hXm : Measurable X) (i L : ℕ) (δ : ℝ≥0) (r : ℝ) :
    MeasurableSet {ω | ∀ m, 1 ≤ m → m ≤ L →
      |DLoc.eval ((i + m) • δ) (X ω) - DLoc.eval (i • δ) (X ω)| ≤ r} := by
  have hset : {ω | ∀ m, 1 ≤ m → m ≤ L →
      |DLoc.eval ((i + m) • δ) (X ω) - DLoc.eval (i • δ) (X ω)| ≤ r} =
      ⋂ m ∈ Finset.Icc 1 L,
        {ω | |DLoc.eval ((i + m) • δ) (X ω) - DLoc.eval (i • δ) (X ω)| ≤ r} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc]
    constructor
    · intro h m hm; exact h m hm.1 hm.2
    · intro h m hm1 hm2; exact h m ⟨hm1, hm2⟩
  rw [hset]
  apply Finset.measurableSet_biInter
  intro m _
  have hmeas : Measurable fun ω =>
      |DLoc.eval ((i + m) • δ) (X ω) - DLoc.eval (i • δ) (X ω)| :=
    continuous_abs.measurable.comp
      (((DLoc.measurable_eval ((i + m) • δ)).comp hXm).sub
        ((DLoc.measurable_eval (i • δ)).comp hXm))
  exact measurableSet_le hmeas measurable_const

/-- Given a maximal bound at a fixed threshold `r` and a nonnegative value `G r`, a non-exit
interval of length `h` has probability at least `1/2`. -/
lemma noExit_levy_prob_ge_half_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (C0 : ℝ) (G : ℝ → ℝ)
    (i L : ℕ) (δ : ℝ≥0) (r h : ℝ)
    (hC0 : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ (t : ℝ≥0),
      P {ω | ∃ u ≤ t, r < |DLoc.eval u (Y ω)|} ≤
        ENNReal.ofReal (C0 * (t : ℝ) * G r))
    (hH : 0 ≤ G r)
    (hC0pos : 0 ≤ C0) (_hLδ : (L : ℝ) * (δ : ℝ) ≤ h)
    (hbound : C0 * ((L : ℝ) * (δ : ℝ)) * G r ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ P.real {ω | ∀ m, 1 ≤ m → m ≤ L →
      |DLoc.eval ((i + m) • δ) (X ω) - DLoc.eval (i • δ) (X ω)| ≤ r} := by
  let Y : Ω → DLoc := fun ω => DLoc.shift (i • δ) (X ω)
  have hY : IsLevyProcess T Y P := isLevyProcess_shift hT hX (i • δ)
  let t : ℝ≥0 := (L : ℝ≥0) * δ
  have htr : (t : ℝ) = (L : ℝ) * (δ : ℝ) := by simp [t]
  let H : ℝ := G r
  have hA0 : 0 ≤ C0 * (t : ℝ) * H :=
    mul_nonneg (mul_nonneg hC0pos t.coe_nonneg) hH
  have hEenn := hC0 hY t
  have hEreal : P.real {ω | ∃ u ≤ t, r < |DLoc.eval u (Y ω)|} ≤
      C0 * (t : ℝ) * H := by
    apply measureReal_le_of_measure_le_ofReal hA0
    simpa only [H] using hEenn
  have hEle : C0 * (t : ℝ) * H ≤ 1 / 2 := by
    rw [htr]
    exact hbound
  have hEhalf : P.real {ω | ∃ u ≤ t, r < |DLoc.eval u (Y ω)|} ≤ 1 / 2 :=
    hEreal.trans hEle
  let Good : Set Ω := {ω | ∀ m, 1 ≤ m → m ≤ L →
      |DLoc.eval ((i + m) • δ) (X ω) - DLoc.eval (i • δ) (X ω)| ≤ r}
  have hGmeas : MeasurableSet Good := measurableSet_noExit_levy hX.measurable i L δ r
  have hsub : Goodᶜ ⊆ {ω | ∃ u ≤ t, r < |DLoc.eval u (Y ω)|} := by
    intro ω hω
    simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall] at hω
    rcases hω with ⟨m, hm1, hmL, hgt⟩
    have hnotle : ¬ |DLoc.eval ((i + m) • δ) (X ω) -
        DLoc.eval (i • δ) (X ω)| ≤ r := hgt
    have hgt' : r < |DLoc.eval ((i + m) • δ) (X ω) -
        DLoc.eval (i • δ) (X ω)| := lt_of_not_ge hnotle
    refine ⟨((m : ℝ≥0) * δ), ?_, ?_⟩
    · have hmL' : (m : ℝ≥0) ≤ (L : ℝ≥0) := by exact_mod_cast hmL
      calc
        (m : ℝ≥0) * δ ≤ (L : ℝ≥0) * δ :=
          mul_le_mul_of_nonneg_right hmL' (by positivity : (0 : ℝ≥0) ≤ δ)
        _ = t := rfl
    · have heq : DLoc.eval ((m : ℝ≥0) * δ) (Y ω) =
          DLoc.eval ((i + m) • δ) (X ω) - DLoc.eval (i • δ) (X ω) := by
        have htime : i • δ + (m : ℝ≥0) * δ = (i + m) • δ := by
          rw [← nsmul_eq_mul, ← add_nsmul]
        change (X ω).1 (i • δ + (m : ℝ≥0) * δ) - (X ω).1 (i • δ) =
          (X ω).1 ((i + m) • δ) - (X ω).1 (i • δ)
        rw [htime]
      simpa only [heq] using hgt'
  have hGc_le : P.real Goodᶜ ≤ 1 / 2 :=
    (measureReal_mono hsub (measure_ne_top P _)).trans hEhalf
  have hcompl := measureReal_compl (μ := P) hGmeas
  have hGreal : P.real Good = 1 - P.real Goodᶜ := by
    rw [hcompl, probReal_univ]
    ring
  rw [hGreal]
  linarith

private lemma gridTau_le_N_add_one (z : ℕ → ℝ) (N : ℕ) (r : ℝ) (j : ℕ) :
    gridTau z N r j ≤ N + 1 := by
  induction j with
  | zero => simp [gridTau_zero]
  | succ j ih =>
      by_cases h : gridTau z N r j < N
      · rw [gridTau_succ_of_lt h]
        exact gridNext_le_N_add_one z N r _
      · rw [gridTau_succ_of_ge (le_of_not_gt h)]
        exact ih

private lemma measurableSet_gridTau_eq_all {Ω : Type*} [MeasurableSpace Ω]
    {z : ℕ → Ω → ℝ} (hz : ∀ l, Measurable (z l)) (N : ℕ) (r : ℝ) (j i : ℕ) :
    MeasurableSet {ω | gridTau (fun l => z l ω) N r j = i} := by
  by_cases hi : i ≤ N
  · exact measurableSet_gridTau_eq_le hz N r j i hi
  · by_cases hi1 : i = N + 1
    · subst i
      exact measurableSet_gridTau_eq_N_add_one hz N r j
    · have hgt : N + 1 < i := by omega
      have hset : {ω | gridTau (fun l => z l ω) N r j = i} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h
        have hle := gridTau_le_N_add_one (fun l => z l ω) N r j
        omega
      rw [hset]
      exact MeasurableSet.empty

private lemma measurableSet_gridTau_le {Ω : Type*} [MeasurableSpace Ω]
    {z : ℕ → Ω → ℝ} (hz : ∀ l, Measurable (z l)) (N : ℕ) (r : ℝ) (j m : ℕ) :
    MeasurableSet {ω | gridTau (fun l => z l ω) N r j ≤ m} := by
  have hset : {ω | gridTau (fun l => z l ω) N r j ≤ m} =
      ⋃ i ∈ Finset.range (m + 1), {ω | gridTau (fun l => z l ω) N r j = i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro h
      exact ⟨gridTau (fun l => z l ω) N r j, by omega, rfl⟩
    · rintro ⟨i, hi, h⟩
      omega
  rw [hset]
  exact Finset.measurableSet_biUnion _ (fun i _ =>
    measurableSet_gridTau_eq_all hz N r j i)

private abbrev PastVec (i : ℕ) := {l // l ∈ Finset.range i} → ℝ
private abbrev FutIdx (i L : ℕ) := {l // l ∈ Finset.Ico i (i + L)}
private abbrev FutVec (i L : ℕ) := FutIdx i L → ℝ

private def extendPast (i : ℕ) (u : PastVec i) : ℕ → ℝ :=
  fun l => if h : l < i then u ⟨l, Finset.mem_range.mpr h⟩ else 0

private def PastTuple {Ω : Type*} (z : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : PastVec i :=
  fun l => z l.1 ω

private def FutureTuple {Ω : Type*} (z : ℕ → Ω → ℝ) (i L : ℕ) (ω : Ω) : FutVec i L :=
  fun l => z l.1 ω

private lemma gridSum_sub_eq_sum_range (z : ℕ → ℝ) (i m : ℕ) :
    gridSum z (i + m) - gridSum z i = ∑ k ∈ Finset.range m, z (i + k) := by
  induction m with
  | zero => simp [gridSum]
  | succ m ih =>
      have hsum : gridSum z (i + (m + 1)) = gridSum z (i + m) + z (i + m) := by
        unfold gridSum
        rw [show i + (m + 1) = (i + m) + 1 by omega, Finset.sum_range_succ]
      calc
        gridSum z (i + (m + 1)) - gridSum z i =
            (gridSum z (i + m) - gridSum z i) + z (i + m) := by
          rw [hsum]; ring
        _ = (∑ k ∈ Finset.range m, z (i + k)) + z (i + m) := by rw [ih]
        _ = ∑ k ∈ Finset.range (m + 1), z (i + k) := by
          rw [Finset.sum_range_succ]

private def noExit {Ω : Type*} (z : ℕ → Ω → ℝ) (i L : ℕ) (r : ℝ) : Set Ω :=
  {ω | ∀ m, 1 ≤ m → m ≤ L →
    |gridSum (fun l => z l ω) (i + m) - gridSum (fun l => z l ω) i| ≤ r}

private def futIndexNat (i L m : ℕ) (hmL : m ≤ L) (k : ℕ) (hk : k < m) : FutIdx i L :=
  ⟨i + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩

private def futureSlice (i L m : ℕ) (hmL : m ≤ L) (r : ℝ) : Set (FutVec i L) :=
  {v | |(∑ k ∈ Finset.range m,
    if hk : k < m then v (futIndexNat i L m hmL k hk) else 0)| ≤ r}

private def futureTarget (i L : ℕ) (r : ℝ) : Set (FutVec i L) :=
  {v | ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hmL : m ≤ L), v ∈ futureSlice i L m hmL r}

private lemma measurableSet_futureTarget (i L : ℕ) (r : ℝ) :
    MeasurableSet (futureTarget i L r) := by
  have hset : futureTarget i L r =
      ⋂ (m : Finset.Icc 1 L),
        futureSlice i L m.1 (Finset.mem_Icc.mp m.2).2 r := by
    ext v
    simp only [futureTarget, futureSlice, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h m
      have hm := Finset.mem_Icc.mp m.2
      exact h m.1 hm.1 hm.2
    · intro h m hm1 hm2
      exact h ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩⟩
  rw [hset]
  apply MeasurableSet.iInter
  intro m
  have hm : m.1 ≤ L := (Finset.mem_Icc.mp m.2).2
  have hcont : Continuous fun v : FutVec i L =>
      ∑ k ∈ Finset.range m.1,
        if hk : k < m.1 then v (futIndexNat i L m.1 hm k hk) else 0 := by
    apply continuous_finsetSum
    intro k hk
    split_ifs with hklt
    · exact continuous_apply _
    · exact continuous_const
  exact measurableSet_le (continuous_abs.measurable.comp hcont.measurable) measurable_const

private lemma noExit_eq_preimage {Ω : Type*} (z : ℕ → Ω → ℝ) (i L : ℕ) (r : ℝ) :
    noExit z i L r = (FutureTuple z i L) ⁻¹' futureTarget i L r := by
  ext ω
  simp only [noExit, futureTarget, futureSlice, Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · intro h m hm1 hm2
    have hslice := h m hm1 hm2
    have hsum : (∑ k ∈ Finset.range m,
        if hk : k < m then FutureTuple z i L ω (futIndexNat i L m hm2 k hk) else 0) =
        ∑ k ∈ Finset.range m, z (i + k) ω := by
      apply Finset.sum_congr rfl
      intro k hk
      have hklt : k < m := Finset.mem_range.mp hk
      rw [dite_eq_left hklt]
      rfl
    rw [gridSum_sub_eq_sum_range] at hslice
    rw [hsum]
    exact hslice
  · intro h m hm1 hm2
    have hno := h m hm1 hm2
    have hsum : (∑ k ∈ Finset.range m,
        if hk : k < m then FutureTuple z i L ω (futIndexNat i L m hm2 k hk) else 0) =
        ∑ k ∈ Finset.range m, z (i + k) ω := by
      apply Finset.sum_congr rfl
      intro k hk
      have hklt : k < m := Finset.mem_range.mp hk
      rw [dite_eq_left hklt]
      rfl
    have hsum' : (∑ k ∈ Finset.range m,
        if hk : k < m then FutureTuple z i L ω (futIndexNat i L m hm2 k hk) else 0) =
        gridSum (fun l => z l ω) (i + m) - gridSum (fun l => z l ω) i :=
      hsum.trans (gridSum_sub_eq_sum_range (fun l => z l ω) i m).symm
    rw [← hsum']
    exact hno

private lemma measurableSet_noExit {Ω : Type*} [MeasurableSpace Ω]
    {z : ℕ → Ω → ℝ} (hz : ∀ l, Measurable (z l)) (i L : ℕ) (r : ℝ) :
    MeasurableSet (noExit z i L r) := by
  have hset : noExit z i L r =
      ⋂ m ∈ Finset.Icc 1 L,
        {ω | |gridSum (fun l => z l ω) (i + m) - gridSum (fun l => z l ω) i| ≤ r} := by
    ext ω
    simp only [noExit, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_Icc]
    constructor
    · intro h m hm; exact h m hm.1 hm.2
    · intro h m hm1 hm2; exact h m ⟨hm1, hm2⟩
  rw [hset]
  exact Finset.measurableSet_biInter _ (fun m _ =>
    measurableSet_abs_gridSum_sub_le hz (i + m) i r)

private def tauPast (N : ℕ) (r : ℝ) (j i : ℕ) : Set (PastVec i) :=
  {u | gridTau (extendPast i u) N r j = i}

private lemma measurableSet_tauPast (N : ℕ) (r : ℝ) (j i : ℕ) (hiN : i ≤ N) :
    MeasurableSet (tauPast N r j i) := by
  have hz : ∀ l, Measurable (fun u : PastVec i => extendPast i u l) := by
    intro l
    by_cases h : l < i
    · have hfun : (fun u : PastVec i => extendPast i u l) =
          fun u => u ⟨l, Finset.mem_range.mpr h⟩ := by
        funext u
        simp [extendPast, h]
      rw [hfun]
      exact measurable_pi_apply _
    · have hfun : (fun u : PastVec i => extendPast i u l) = fun _ => (0 : ℝ) := by
        funext u
        simp [extendPast, h]
      rw [hfun]
      exact measurable_const
  exact measurableSet_gridTau_eq_le hz N r j i hiN

private lemma tau_eq_preimage {Ω : Type*} (z : ℕ → Ω → ℝ) {N : ℕ} {r : ℝ} {j i : ℕ}
    (hiN : i ≤ N) :
    {ω | gridTau (fun l => z l ω) N r j = i} =
      (PastTuple z i) ⁻¹' tauPast N r j i := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, tauPast]
  constructor
  · intro h
    have hagree : ∀ l < i, z l ω = extendPast i (PastTuple z i ω) l := by
      intro l hl
      simp [extendPast, PastTuple, hl]
    exact gridTau_eq_of_agree (z := fun l => z l ω)
      (z' := extendPast i (PastTuple z i ω)) (N := N) (r := r) j i hiN h hagree
  · intro h
    have hagree : ∀ l < i, extendPast i (PastTuple z i ω) l = z l ω := by
      intro l hl
      simp [extendPast, PastTuple, hl]
    exact gridTau_eq_of_agree (z := extendPast i (PastTuple z i ω))
      (z' := fun l => z l ω) (N := N) (r := r) j i hiN h hagree

private lemma measureReal_inter_preimage_eq_mul_of_iIndep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {z : ℕ → Ω → ℝ} (hzm : ∀ l, Measurable (z l))
    (hzi : iIndepFun z P) (i L : ℕ) {A : Set (PastVec i)} {F : Set (FutVec i L)}
    (hA : MeasurableSet A) (hF : MeasurableSet F) :
    P.real ((PastTuple z i) ⁻¹' A ∩ (FutureTuple z i L) ⁻¹' F) =
      P.real ((PastTuple z i) ⁻¹' A) * P.real ((FutureTuple z i L) ⁻¹' F) := by
  have hdisj : Disjoint (Finset.range i) (Finset.Ico i (i + L)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    have hxlt := Finset.mem_range.mp hx
    have hxge := (Finset.mem_Ico.mp hx').1
    omega
  have hind := hzi.indepFun_finset (Finset.range i) (Finset.Ico i (i + L)) hdisj hzm
  have hme := hind.measure_inter_preimage_eq_mul A F hA hF
  change P.real ((fun a (l : Finset.range i) => z l a) ⁻¹' A ∩
      (fun a (l : Finset.Ico i (i + L)) => z l a) ⁻¹' F) =
    P.real ((fun a (l : Finset.range i) => z l a) ⁻¹' A) *
      P.real ((fun a (l : Finset.Ico i (i + L)) => z l a) ⁻¹' F)
  rw [measureReal_def, measureReal_def, measureReal_def, hme, ENNReal.toReal_mul]

private lemma measureReal_le_two_inter_of_indep {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {A F : Set Ω}
    (hAF : P.real (A ∩ F) = P.real A * P.real F) (hFhalf : (1 / 2 : ℝ) ≤ P.real F) :
    P.real A ≤ 2 * P.real (A ∩ F) := by
  have hA0 : 0 ≤ P.real A := measureReal_nonneg
  rw [hAF]
  nlinarith

private def GridGood {Ω : Type*} (z : ℕ → Ω → ℝ) (N : ℕ) (r : ℝ) (K j : ℕ) : Set Ω :=
  {ω | gridTau (fun l => z l ω) N r j < N ∧
    (gridTau (fun l => z l ω) N r j + K < gridTau (fun l => z l ω) N r (j + 1) ∨
      gridTau (fun l => z l ω) N r (j + 1) = N + 1)}

private lemma measurableSet_GridGood {Ω : Type*} [MeasurableSpace Ω]
    {z : ℕ → Ω → ℝ} (hz : ∀ l, Measurable (z l)) (N : ℕ) (r : ℝ) (K j : ℕ) :
    MeasurableSet (GridGood z N r K j) := by
  have hset : GridGood z N r K j =
      ⋃ k ∈ Finset.range N,
        ({ω | gridTau (fun l => z l ω) N r j = k} ∩
          (({ω | gridTau (fun l => z l ω) N r (j + 1) ≤ k + K})ᶜ ∪
            {ω | gridTau (fun l => z l ω) N r (j + 1) = N + 1})) := by
    ext ω
    simp only [GridGood, Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union, not_le]
    constructor
    · rintro ⟨hjN, hgap | hterm⟩
      · refine ⟨gridTau (fun l => z l ω) N r j, hjN, rfl, Or.inl hgap⟩
      · refine ⟨gridTau (fun l => z l ω) N r j, hjN, rfl, Or.inr hterm⟩
    · rintro ⟨k, hkN, hk, hgap | hterm⟩
      · refine ⟨by rw [hk]; exact hkN, Or.inl ?_⟩
        rw [hk]
        exact hgap
      · exact ⟨by rw [hk]; exact hkN, Or.inr hterm⟩
  rw [hset]
  exact Finset.measurableSet_biUnion _ (fun k hk => by
    have hkN : k < N := Finset.mem_range.mp hk
    exact (measurableSet_gridTau_eq_all hz N r j k).inter
      ((measurableSet_gridTau_le hz N r (j + 1) (k + K)).compl.union
        (measurableSet_gridTau_eq_N_add_one hz N r (j + 1))))

private lemma mem_gridGood_of_noExit {Ω : Type*} {z : ℕ → Ω → ℝ} {N : ℕ} {r : ℝ}
    {K j i : ℕ} {ω : Ω} (hiN : i < N)
    (hτ : gridTau (fun l => z l ω) N r j = i)
    (hno : ω ∈ noExit z i (min K (N - i)) r) :
    ω ∈ GridGood z N r K j := by
  let zω : ℕ → ℝ := fun l => z l ω
  have hsucc : gridTau zω N r (j + 1) = gridNext zω N r i := by
    have hlt : gridTau zω N r j < N := by rw [hτ]; exact hiN
    have := gridTau_succ_of_lt hlt
    rwa [hτ] at this
  have hτN : gridTau zω N r j < N := by rw [hτ]; exact hiN
  rw [GridGood, Set.mem_ofPred_eq]
  refine ⟨hτN, ?_⟩
  rw [hτ]
  by_cases hKN : i + K ≤ N
  · have hmin : min K (N - i) = K := min_eq_left (by omega)
    have hnoK : ∀ m, 1 ≤ m → m ≤ K →
        |gridSum zω (i + m) - gridSum zω i| ≤ r := by
      intro m hm1 hmK
      have := hno m hm1 (by rwa [hmin])
      exact this
    by_cases hterm : gridTau zω N r (j + 1) = N + 1
    · exact Or.inr hterm
    · left
      have hnxtN : gridTau zω N r (j + 1) ≤ N := by
        have := gridTau_le_N_add_one zω N r (j + 1)
        omega
      have hki : i < gridTau zω N r (j + 1) := by
        rw [hsucc]
        exact gridNext_gt (z := zω) (N := N) (r := r) hiN
      by_contra hnot
      have hnle : gridTau zω N r (j + 1) ≤ i + K := le_of_not_gt hnot
      have hwit := (gridNext_eq_of_lt (z := zω) (N := N) (r := r) hki hnxtN).mp hsucc.symm
      have hm1 : 1 ≤ gridTau zω N r (j + 1) - i := by omega
      have hmK : gridTau zω N r (j + 1) - i ≤ K := by omega
      have hbound := hnoK (gridTau zω N r (j + 1) - i) hm1 hmK
      rw [Nat.add_sub_of_le hki.le] at hbound
      exact not_lt_of_ge hbound hwit.1
  · have hmin : min K (N - i) = N - i := min_eq_right (by omega)
    have hnoN : ∀ m, 1 ≤ m → m ≤ N - i →
        |gridSum zω (i + m) - gridSum zω i| ≤ r := by
      intro m hm1 hmN
      exact hno m hm1 (by rwa [hmin])
    have hnextN1 : gridNext zω N r i = N + 1 := by
      rw [gridNext_eq_N_add_one]
      intro l hil hlN hgt
      have hm1 : 1 ≤ l - i := by omega
      have hmN : l - i ≤ N - i := by omega
      have hbound := hnoN (l - i) hm1 hmN
      rw [Nat.add_sub_of_le hil.le] at hbound
      exact not_lt_of_ge hbound hgt
    rw [hsucc, hnextN1]
    exact Or.inr rfl

private lemma measureReal_tau_eq_le_two_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : ℕ → Ω → ℝ} (hzm : ∀ l, Measurable (z l))
    (hzi : iIndepFun z P) (N : ℕ) (r : ℝ) (K j i : ℕ) (hiN : i < N)
    (hFhalf : (1 / 2 : ℝ) ≤ P.real (noExit z i (min K (N - i)) r)) :
    P.real {ω | gridTau (fun l => z l ω) N r j = i} ≤
      2 * P.real ({ω | gridTau (fun l => z l ω) N r j = i} ∩ GridGood z N r K j) := by
  let A : Set Ω := {ω | gridTau (fun l => z l ω) N r j = i}
  let F : Set Ω := noExit z i (min K (N - i)) r
  have hAmeas : MeasurableSet A := measurableSet_gridTau_eq_le hzm N r j i hiN.le
  have hFmeas : MeasurableSet F := measurableSet_noExit hzm i (min K (N - i)) r
  have hAeq : A = (PastTuple z i) ⁻¹' tauPast N r j i :=
    tau_eq_preimage z hiN.le
  have hFeq : F = (FutureTuple z i (min K (N - i))) ⁻¹'
      futureTarget i (min K (N - i)) r := noExit_eq_preimage z i (min K (N - i)) r
  have hAF : P.real (A ∩ F) = P.real A * P.real F := by
    rw [hAeq, hFeq]
    exact measureReal_inter_preimage_eq_mul_of_iIndep hzm hzi i (min K (N - i))
      (measurableSet_tauPast N r j i hiN.le) (measurableSet_futureTarget _ _ _)
  have h1 : P.real A ≤ 2 * P.real (A ∩ F) :=
    measureReal_le_two_inter_of_indep hAF hFhalf
  have hsub : A ∩ F ⊆ A ∩ GridGood z N r K j := by
    intro ω hω
    refine ⟨hω.1, ?_⟩
    exact mem_gridGood_of_noExit (z := z) (N := N) (r := r) (K := K) (j := j)
      (i := i) (ω := ω) hiN hω.1 hω.2
  have h2 : P.real (A ∩ F) ≤ P.real (A ∩ GridGood z N r K j) :=
    measureReal_mono hsub (measure_ne_top P _)
  linarith

private lemma gridGoodCount_le {z : ℕ → ℝ} {N : ℕ} {r : ℝ} {K : ℕ} (hK : 0 < K) :
    (∑ j ∈ Finset.range N,
      if gridTau z N r j < N ∧
        (gridTau z N r j + K < gridTau z N r (j + 1) ∨
          gridTau z N r (j + 1) = N + 1)
      then (1 : ℝ) else 0) ≤ 1 + (N : ℝ) / (K : ℝ) := by
  classical
  let good : ℕ → Prop := fun j =>
    gridTau z N r j < N ∧
      (gridTau z N r j + K < gridTau z N r (j + 1) ∨
        gridTau z N r (j + 1) = N + 1)
  let S := (Finset.range N).filter good
  let T := S.filter (fun j => gridTau z N r (j + 1) ≠ N + 1)
  let U := S.filter (fun j => gridTau z N r (j + 1) = N + 1)
  have hsum : (∑ j ∈ Finset.range N, if good j then (1 : ℝ) else 0) = (S.card : ℝ) := by
    have hnat : (∑ j ∈ Finset.range N, if good j then (1 : ℕ) else 0) = S.card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact_mod_cast hnat
  have hUcard : U.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have haS := (Finset.mem_filter.mp ha).1
    have hbS := (Finset.mem_filter.mp hb).1
    have haTerm : gridTau z N r (a + 1) = N + 1 := (Finset.mem_filter.mp ha).2
    have hbTerm : gridTau z N r (b + 1) = N + 1 := (Finset.mem_filter.mp hb).2
    have haGood : good a := (Finset.mem_filter.mp haS).2
    have hbGood : good b := (Finset.mem_filter.mp hbS).2
    have haN : gridTau z N r a < N := haGood.1
    have hbN : gridTau z N r b < N := hbGood.1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hmono := gridTau_mono z N r (Nat.succ_le_of_lt hab)
      have hle : N + 1 ≤ gridTau z N r b := by
        calc
          N + 1 = gridTau z N r (a + 1) := haTerm.symm
          _ ≤ gridTau z N r b := hmono
      exact (not_lt_of_ge hle) (lt_trans hbN (Nat.lt_succ_self N))
    · have hmono := gridTau_mono z N r (Nat.succ_le_of_lt hba)
      have hle : N + 1 ≤ gridTau z N r a := by
        calc
          N + 1 = gridTau z N r (b + 1) := hbTerm.symm
          _ ≤ gridTau z N r a := hmono
      exact (not_lt_of_ge hle) (lt_trans haN (Nat.lt_succ_self N))
  let block : ℕ → Finset ℕ := fun j =>
    Finset.Ico (gridTau z N r j) (gridTau z N r j + K + 1)
  have hdisj : (T : Set ℕ).PairwiseDisjoint block := by
    intro a ha b hb hne
    have haS := (Finset.mem_filter.mp ha).1
    have hbS := (Finset.mem_filter.mp hb).1
    have haGood : good a := (Finset.mem_filter.mp haS).2
    have hbGood : good b := (Finset.mem_filter.mp hbS).2
    have haNot : gridTau z N r (a + 1) ≠ N + 1 := (Finset.mem_filter.mp ha).2
    have hbNot : gridTau z N r (b + 1) ≠ N + 1 := (Finset.mem_filter.mp hb).2
    have haGap : gridTau z N r a + K < gridTau z N r (a + 1) := by
      rcases haGood.2 with h | h
      · exact h
      · exact (haNot h).elim
    have hbGap : gridTau z N r b + K < gridTau z N r (b + 1) := by
      rcases hbGood.2 with h | h
      · exact h
      · exact (hbNot h).elim
    change Disjoint (block a) (block b)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [block, Finset.mem_Ico] at hxa hxb
    rcases lt_or_gt_of_ne hne with hab | hba
    · have hmono := gridTau_mono z N r (Nat.succ_le_of_lt hab)
      have hbound : gridTau z N r a + K + 1 ≤ gridTau z N r b :=
        le_trans (Nat.succ_le_of_lt haGap) hmono
      omega
    · have hmono := gridTau_mono z N r (Nat.succ_le_of_lt hba)
      have hbound : gridTau z N r b + K + 1 ≤ gridTau z N r a :=
        le_trans (Nat.succ_le_of_lt hbGap) hmono
      omega
  have hsubN : T.biUnion block ⊆ Finset.range N := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨a, haT, hxa⟩
    have haS := (Finset.mem_filter.mp haT).1
    have haGood : good a := (Finset.mem_filter.mp haS).2
    have haNot : gridTau z N r (a + 1) ≠ N + 1 := (Finset.mem_filter.mp haT).2
    have haGap : gridTau z N r a + K < gridTau z N r (a + 1) := by
      rcases haGood.2 with h | h
      · exact h
      · exact (haNot h).elim
    have hleNext : gridTau z N r (a + 1) ≤ N + 1 := gridTau_le_N_add_one z N r (a + 1)
    simp only [block, Finset.mem_Ico] at hxa
    simp only [Finset.mem_range]
    omega
  have hcardUnionLe : (T.biUnion block).card ≤ N := by
    simpa using Finset.card_le_card hsubN
  have hcardUnion : (T.biUnion block).card = T.card * (K + 1) := by
    rw [Finset.card_biUnion hdisj]
    have hblockcard : ∀ a ∈ T, (block a).card = K + 1 := by
      intro a _
      simp [block]
      omega
    calc
      (∑ a ∈ T, (block a).card) = ∑ _a ∈ T, (K + 1) := Finset.sum_congr rfl hblockcard
      _ = T.card * (K + 1) := by simp
  have hTKle : T.card * (K + 1) ≤ N := by
    rwa [hcardUnion] at hcardUnionLe
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hTreal : (T.card : ℝ) ≤ (N : ℝ) / (K : ℝ) := by
    have hcast : (T.card : ℝ) * ((K : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast hTKle
    have hdenpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have hle1 : (T.card : ℝ) ≤ (N : ℝ) / ((K : ℝ) + 1) := by
      rw [le_div_iff₀ hdenpos]
      simpa [mul_comm] using hcast
    have hle2 : (N : ℝ) / ((K : ℝ) + 1) ≤ (N : ℝ) / (K : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg N) hKposR (by linarith)
    exact hle1.trans hle2
  have hpartition : S.card = T.card + U.card := by
    have h := Finset.card_filter_add_card_filter_not (s := S)
      (p := fun j => gridTau z N r (j + 1) = N + 1)
    have hU : S.filter (fun j => gridTau z N r (j + 1) = N + 1) = U := rfl
    have hT : S.filter (fun j => ¬ gridTau z N r (j + 1) = N + 1) = T := by
      ext j; simp [T]
    rw [hU, hT] at h
    omega
  have hSreal : (S.card : ℝ) ≤ 1 + (N : ℝ) / (K : ℝ) := by
    have hPartR : (S.card : ℝ) = (T.card : ℝ) + (U.card : ℝ) := by exact_mod_cast hpartition
    have hUR : (U.card : ℝ) ≤ 1 := by exact_mod_cast hUcard
    linarith
  have hsum' : (∑ j ∈ Finset.range N, if good j then (1 : ℝ) else 0) = (S.card : ℝ) := hsum
  rw [hsum']
  exact hSreal

private lemma measureReal_tau_lt_le_two_good {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : ℕ → Ω → ℝ} (hzm : ∀ l, Measurable (z l))
    (hzi : iIndepFun z P) (N : ℕ) (r : ℝ) (K j : ℕ) (_hK : 0 < K)
    (hblock : ∀ i < N, (1 / 2 : ℝ) ≤ P.real (noExit z i (min K (N - i)) r)) :
    P.real {ω | gridTau (fun l => z l ω) N r j < N} ≤
      2 * P.real (GridGood z N r K j) := by
  let A : ℕ → Set Ω := fun i => {ω | gridTau (fun l => z l ω) N r j = i}
  have hAmeas : ∀ i ∈ Finset.range N, MeasurableSet (A i) := by
    intro i hi
    exact measurableSet_gridTau_eq_le hzm N r j i (Finset.mem_range.mp hi).le
  have hdisjA : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint A := by
    intro a _ b _ hne
    change Disjoint (A a) (A b)
    rw [Set.disjoint_left]
    intro ω ha hb
    exact hne (ha.symm.trans hb)
  have hAunion : {ω | gridTau (fun l => z l ω) N r j < N} =
      ⋃ i ∈ Finset.range N, A i := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · intro h; exact ⟨gridTau (fun l => z l ω) N r j, h, rfl⟩
    · rintro ⟨i, hi, h⟩
      rw [h]
      exact hi
  have hsumA : P.real {ω | gridTau (fun l => z l ω) N r j < N} =
      ∑ i ∈ Finset.range N, P.real (A i) := by
    rw [hAunion]
    exact measureReal_biUnion_finset hdisjA hAmeas
  have hGmeas : MeasurableSet (GridGood z N r K j) :=
    measurableSet_GridGood hzm N r K j
  let B : ℕ → Set Ω := fun i => A i ∩ GridGood z N r K j
  have hBmeas : ∀ i ∈ Finset.range N, MeasurableSet (B i) := by
    intro i hi; exact (hAmeas i hi).inter hGmeas
  have hdisjB : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint B := by
    intro a ha b hb hne
    exact (hdisjA.disjoint_of_ne ha hb hne).mono Set.inter_subset_left Set.inter_subset_left
  have hBsum : ∑ i ∈ Finset.range N, P.real (B i) =
      P.real (⋃ i ∈ Finset.range N, B i) := by
    exact (measureReal_biUnion_finset hdisjB hBmeas).symm
  have hBsub : (⋃ i ∈ Finset.range N, B i) ⊆ GridGood z N r K j := by
    intro ω hω
    simp only [Set.mem_iUnion, B, Set.mem_inter_iff] at hω
    rcases hω with ⟨i, _, _, hG⟩
    exact hG
  have hBle : ∑ i ∈ Finset.range N, P.real (B i) ≤ P.real (GridGood z N r K j) := by
    rw [hBsum]
    exact measureReal_mono hBsub (measure_ne_top P _)
  calc
    P.real {ω | gridTau (fun l => z l ω) N r j < N}
        = ∑ i ∈ Finset.range N, P.real (A i) := hsumA
    _ ≤ ∑ i ∈ Finset.range N, 2 * P.real (B i) := by
      apply Finset.sum_le_sum
      intro i hi
      have hiN : i < N := Finset.mem_range.mp hi
      have hle := measureReal_tau_eq_le_two_good (z := z) hzm hzi N r K j i hiN
        (hblock i hiN)
      simpa only [A, B] using hle
    _ = 2 * ∑ i ∈ Finset.range N, P.real (B i) := by rw [Finset.mul_sum]
    _ ≤ 2 * P.real (GridGood z N r K j) := mul_le_mul_of_nonneg_left hBle (by norm_num)

private lemma integrable_indicator_one_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {s : Set Ω} (hs : MeasurableSet s) :
    Integrable (s.indicator (fun _ : Ω => (1 : ℝ))) P := by
  apply Integrable.of_bound
    ((measurable_const : Measurable fun _ : Ω => (1 : ℝ)).indicator hs).aestronglyMeasurable 1
  filter_upwards with ω
  by_cases hω : ω ∈ s <;> simp [Set.indicator, hω]

private lemma expected_gridCount_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {z : ℕ → Ω → ℝ} (hzm : ∀ l, Measurable (z l))
    (hzi : iIndepFun z P) {N : ℕ} {r : ℝ} {K : ℕ} (hK : 0 < K)
    (hblock : ∀ i < N, (1 / 2 : ℝ) ≤ P.real (noExit z i (min K (N - i)) r)) :
    ∫ ω, (gridCount (fun l => z l ω) N r : ℝ) ∂P ≤ 2 * (1 + (N : ℝ) / (K : ℝ)) := by
  let A : ℕ → Set Ω := fun j => {ω | gridTau (fun l => z l ω) N r j < N}
  let G : ℕ → Set Ω := fun j => GridGood z N r K j
  have hAmeas : ∀ j, MeasurableSet (A j) := by
    intro j
    exact measurableSet_gridTau_lt hzm N r j
  have hGmeas : ∀ j, MeasurableSet (G j) := by
    intro j
    exact measurableSet_GridGood hzm N r K j
  have hJrepr : (fun ω => (gridCount (fun l => z l ω) N r : ℝ)) =
      fun ω => ∑ j ∈ Finset.range N, (A j).indicator (fun _ : Ω => (1 : ℝ)) ω := by
    funext ω
    simp only [gridCount, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : gridTau (fun l => z l ω) N r j < N <;>
      simp [A, Set.indicator, hj]
  have hGrepr : (fun ω => ∑ j ∈ Finset.range N,
      (if gridTau (fun l => z l ω) N r j < N ∧
        (gridTau (fun l => z l ω) N r j + K < gridTau (fun l => z l ω) N r (j + 1) ∨
          gridTau (fun l => z l ω) N r (j + 1) = N + 1)
       then (1 : ℝ) else 0)) =
      fun ω => ∑ j ∈ Finset.range N, (G j).indicator (fun _ : Ω => (1 : ℝ)) ω := by
    funext ω
    apply Finset.sum_congr rfl
    intro j _
    by_cases hg : gridTau (fun l => z l ω) N r j < N ∧
      (gridTau (fun l => z l ω) N r j + K < gridTau (fun l => z l ω) N r (j + 1) ∨
        gridTau (fun l => z l ω) N r (j + 1) = N + 1)
    · simp [G, GridGood, Set.indicator, hg]
    · simp [G, GridGood, Set.indicator, hg]
  have hintA : ∀ j, Integrable ((A j).indicator (fun _ : Ω => (1 : ℝ))) P :=
    fun j => integrable_indicator_one_prob (hAmeas j)
  have hintG : ∀ j, Integrable ((G j).indicator (fun _ : Ω => (1 : ℝ))) P :=
    fun j => integrable_indicator_one_prob (hGmeas j)
  have hJint : ∫ ω, (gridCount (fun l => z l ω) N r : ℝ) ∂P =
      ∑ j ∈ Finset.range N, P.real (A j) := by
    rw [hJrepr, integral_finsetSum _ (fun j _ => hintA j)]
    apply Finset.sum_congr rfl
    intro j _
    exact integral_indicator_one (μ := P) (hAmeas j)
  have hGint : ∫ ω, (∑ j ∈ Finset.range N,
      if gridTau (fun l => z l ω) N r j < N ∧
        (gridTau (fun l => z l ω) N r j + K < gridTau (fun l => z l ω) N r (j + 1) ∨
          gridTau (fun l => z l ω) N r (j + 1) = N + 1)
       then (1 : ℝ) else 0) ∂P =
      ∑ j ∈ Finset.range N, P.real (G j) := by
    rw [hGrepr, integral_finsetSum _ (fun j _ => hintG j)]
    apply Finset.sum_congr rfl
    intro j _
    exact integral_indicator_one (μ := P) (hGmeas j)
  have hstep : ∑ j ∈ Finset.range N, P.real (A j) ≤
      2 * ∑ j ∈ Finset.range N, P.real (G j) := by
    calc
      ∑ j ∈ Finset.range N, P.real (A j)
          ≤ ∑ j ∈ Finset.range N, 2 * P.real (G j) := by
        apply Finset.sum_le_sum
        intro j _
        exact measureReal_tau_lt_le_two_good (z := z) hzm hzi N r K j hK hblock
      _ = 2 * ∑ j ∈ Finset.range N, P.real (G j) := by rw [Finset.mul_sum]
  have hGbound : ∫ ω, (∑ j ∈ Finset.range N,
      if gridTau (fun l => z l ω) N r j < N ∧
        (gridTau (fun l => z l ω) N r j + K < gridTau (fun l => z l ω) N r (j + 1) ∨
          gridTau (fun l => z l ω) N r (j + 1) = N + 1)
       then (1 : ℝ) else 0) ∂P ≤ 1 + (N : ℝ) / (K : ℝ) := by
    have hconstInt : Integrable (fun _ : Ω => (1 + (N : ℝ) / (K : ℝ))) P := integrable_const _
    have hsumInt : Integrable (fun ω => ∑ j ∈ Finset.range N,
        if gridTau (fun l => z l ω) N r j < N ∧
          (gridTau (fun l => z l ω) N r j + K < gridTau (fun l => z l ω) N r (j + 1) ∨
            gridTau (fun l => z l ω) N r (j + 1) = N + 1)
         then (1 : ℝ) else 0) P := by
      rw [hGrepr]
      exact integrable_finsetSum (Finset.range N) (fun j _ => hintG j)
    calc
      ∫ ω, (∑ j ∈ Finset.range N,
          if gridTau (fun l => z l ω) N r j < N ∧
            (gridTau (fun l => z l ω) N r j + K < gridTau (fun l => z l ω) N r (j + 1) ∨
              gridTau (fun l => z l ω) N r (j + 1) = N + 1)
           then (1 : ℝ) else 0) ∂P
          ≤ ∫ _ : Ω, (1 + (N : ℝ) / (K : ℝ)) ∂P := by
        apply integral_mono hsumInt hconstInt
        intro ω
        exact gridGoodCount_le (z := fun l => z l ω) (N := N) (r := r) (K := K) hK
      _ = 1 + (N : ℝ) / (K : ℝ) := by
        rw [integral_const, probReal_univ]
        simp
  rw [hJint]
  calc
    ∑ j ∈ Finset.range N, P.real (A j)
        ≤ 2 * ∑ j ∈ Finset.range N, P.real (G j) := hstep
    _ = 2 * ∫ ω, (∑ j ∈ Finset.range N,
        if gridTau (fun l => z l ω) N r j < N ∧
          (gridTau (fun l => z l ω) N r j + K < gridTau (fun l => z l ω) N r (j + 1) ∨
            gridTau (fun l => z l ω) N r (j + 1) = N + 1)
         then (1 : ℝ) else 0) ∂P := by rw [hGint]
    _ ≤ 2 * (1 + (N : ℝ) / (K : ℝ)) := by
      gcongr

private lemma gridVal_restrict {Ω : Type*} (X : Ω → DLoc) (b : ℝ≥0) (hb0 : 0 ≤ (b : ℝ))
    (δ : ℝ≥0) {N : ℕ} (hN : (N : ℝ) * (δ : ℝ) = (b : ℝ)) {i : ℕ} (hi : i ≤ N) (ω : Ω) :
    gridVal (DLoc.restrict b (X ω)) hb0 (δ : ℝ) δ.coe_nonneg i =
      DLoc.eval (i • δ) (X ω) := by
  have hmin : min ((i : ℝ) * (δ : ℝ)) (b : ℝ) = (i : ℝ) * (δ : ℝ) := by
    apply min_eq_left
    calc
      (i : ℝ) * (δ : ℝ) ≤ (N : ℝ) * (δ : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) δ.coe_nonneg
      _ = (b : ℝ) := hN
  unfold gridVal DLoc.restrict DLoc.eval
  simp only [hmin]
  change (X ω).1 ⟨(i : ℝ) * (δ : ℝ), _⟩ = (X ω).1 (i • δ)
  refine congrArg (X ω).1 ?_
  apply Subtype.ext
  change (i : ℝ) * (δ : ℝ) = ((i • δ : ℝ≥0) : ℝ)
  rw [nsmul_eq_mul]
  push_cast
  ring

private lemma gridZ_restrict_eq {Ω : Type*} (X : Ω → DLoc) (b : ℝ≥0) (hb0 : 0 ≤ (b : ℝ))
    (δ : ℝ≥0) {N : ℕ} (hN : (N : ℝ) * (δ : ℝ) = (b : ℝ)) {l : ℕ} (hl : l < N) (ω : Ω) :
    gridZ (DLoc.restrict b (X ω)) hb0 (δ : ℝ) δ.coe_nonneg l =
      DLoc.eval ((l + 1) • δ) (X ω) - DLoc.eval (l • δ) (X ω) := by
  unfold gridZ
  rw [gridVal_restrict X b hb0 δ hN (Nat.succ_le_of_lt hl) ω,
    gridVal_restrict X b hb0 δ hN hl.le ω]

private lemma gridCount_eq_of_agree_N {z z' : ℕ → ℝ} {N : ℕ} {r : ℝ}
    (h : ∀ l < N, z l = z' l) : gridCount z N r = gridCount z' N r := by
  unfold gridCount
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j < N := Finset.mem_range.mp hj
  have hiff : gridTau z N r j < N ↔ gridTau z' N r j < N := by
    constructor
    · intro hz
      have htarget : gridTau z' N r j = gridTau z N r j :=
        gridTau_eq_of_agree (z := z) (z' := z') (N := N) (r := r) j
          (gridTau z N r j) hz.le rfl (fun l hl => h l (lt_trans hl hz))
      rw [htarget]
      exact hz
    · intro hz'
      have htarget : gridTau z N r j = gridTau z' N r j :=
        gridTau_eq_of_agree (z := z') (z' := z) (N := N) (r := r) j
          (gridTau z' N r j) hz'.le rfl
          (fun l hl => (h l (lt_trans hl hz')).symm)
      rw [htarget]
      exact hz'
  by_cases h1 : gridTau z N r j < N
  · have h2 := hiff.mp h1
    simp [h1, h2]
  · have h2 : ¬ gridTau z' N r j < N := fun hh => h1 (hiff.mpr hh)
    simp [h1, h2]

private lemma measurable_gridVal {b : ℝ} (hb0 : 0 ≤ b) (δ : ℝ) (hδ : 0 ≤ δ) (i : ℕ) :
    Measurable (fun g : D b ℝ => gridVal g hb0 δ hδ i) := by
  unfold gridVal
  exact measurable_eval _

private lemma measurable_gridZ {b : ℝ} (hb0 : 0 ≤ b) (δ : ℝ) (hδ : 0 ≤ δ) (l : ℕ) :
    Measurable (fun g : D b ℝ => gridZ g hb0 δ hδ l) := by
  unfold gridZ
  exact (measurable_gridVal hb0 δ hδ (l + 1)).sub (measurable_gridVal hb0 δ hδ l)

private lemma measurable_gridCount_real {Ω : Type*} [MeasurableSpace Ω] {z : ℕ → Ω → ℝ}
    (hzm : ∀ l, Measurable (z l)) (N : ℕ) (r : ℝ) :
    Measurable (fun ω => (gridCount (fun l => z l ω) N r : ℝ)) := by
  have hrepr : (fun ω => (gridCount (fun l => z l ω) N r : ℝ)) =
      fun ω => ∑ j ∈ Finset.range N,
        ({ω | gridTau (fun l => z l ω) N r j < N}.indicator (fun _ : Ω => (1 : ℝ))) ω := by
    funext ω
    simp only [gridCount, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : gridTau (fun l => z l ω) N r j < N <;>
      simp [Set.indicator, hj]
  rw [hrepr]
  exact Finset.measurable_sum (Finset.range N) (fun j _ =>
    measurable_const.indicator (measurableSet_gridTau_lt hzm N r j))

private lemma integrable_gridCount_real {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {z : ℕ → Ω → ℝ} (hzm : ∀ l, Measurable (z l)) (N : ℕ) (r : ℝ) :
    Integrable (fun ω => (gridCount (fun l => z l ω) N r : ℝ)) P := by
  apply Integrable.of_bound (measurable_gridCount_real hzm N r).aestronglyMeasurable (N : ℝ)
  filter_upwards with ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast gridCount_le_N (fun l => z l ω) N r

private lemma gridSum_levy_eval (X : DLoc) (δ : ℝ≥0) (k : ℕ) :
    gridSum (fun l => DLoc.eval ((l + 1) • δ) X - DLoc.eval (l • δ) X) k =
      DLoc.eval (k • δ) X - DLoc.eval 0 X := by
  unfold gridSum
  exact sum_range_sub_eq (f := fun l => DLoc.eval (l • δ) X) k

private lemma noExit_levy_eq {Ω : Type*} (X : Ω → DLoc) (δ : ℝ≥0) (i L : ℕ) (r : ℝ) :
    noExit (fun l ω => DLoc.eval ((l + 1) • δ) (X ω) - DLoc.eval (l • δ) (X ω)) i L r =
      {ω | ∀ m, 1 ≤ m → m ≤ L →
        |DLoc.eval ((i + m) • δ) (X ω) - DLoc.eval (i • δ) (X ω)| ≤ r} := by
  ext ω
  simp only [noExit, Set.mem_ofPred_eq]
  have hgrid : ∀ k, gridSum (fun l =>
      DLoc.eval ((l + 1) • δ) (X ω) - DLoc.eval (l • δ) (X ω)) k =
      DLoc.eval (k • δ) (X ω) - DLoc.eval 0 (X ω) :=
    fun k => gridSum_levy_eval (X ω) δ k
  constructor
  · intro h m hm1 hm2
    have hh := h m hm1 hm2
    rw [hgrid (i + m), hgrid i] at hh
    simpa only [sub_sub_sub_cancel_right] using hh
  · intro h m hm1 hm2
    have hh := h m hm1 hm2
    rw [hgrid (i + m), hgrid i]
    simpa only [sub_sub_sub_cancel_right] using hh

private def gridN (n : ℕ) : ℕ := 2 ^ n

private noncomputable def gridDelta (b : ℝ≥0) (n : ℕ) : ℝ≥0 := b / (gridN n : ℝ≥0)

private lemma gridN_pos (n : ℕ) : 0 < gridN n := by
  unfold gridN
  positivity

private lemma gridDelta_coe_eq_div (b : ℝ≥0) (n : ℕ) :
    (gridDelta b n : ℝ) = (b : ℝ) / (gridN n : ℝ) := by
  simp only [gridDelta, NNReal.coe_div, NNReal.coe_natCast]

private lemma gridDelta_mul_eq (b : ℝ≥0) (n : ℕ) :
    (gridN n : ℝ) * (gridDelta b n : ℝ) = (b : ℝ) := by
  simp only [gridN, gridDelta, NNReal.coe_div, NNReal.coe_natCast]
  have hN0 : ((2 ^ n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hN0]

private noncomputable def DPathGridCount (b : ℝ≥0) (g : D (b : ℝ) ℝ) (n : ℕ) (r : ℝ) : ℕ :=
  gridCount (gridZ g b.coe_nonneg (gridDelta b n : ℝ) (gridDelta b n).coe_nonneg) (gridN n) r

private lemma DPathGridCount_restrict_eq {Ω : Type*} (b : ℝ≥0) (_hb : 0 < b) (X : Ω → DLoc)
    (n : ℕ) (r : ℝ) (ω : Ω) :
    DPathGridCount b (DLoc.restrict b (X ω)) n r =
      gridCount (fun l => DLoc.eval ((l + 1) • gridDelta b n) (X ω) -
        DLoc.eval (l • gridDelta b n) (X ω)) (gridN n) r := by
  unfold DPathGridCount
  apply gridCount_eq_of_agree_N
  intro l hl
  exact gridZ_restrict_eq (X := X) (b := b) b.coe_nonneg (gridDelta b n)
    (gridDelta_mul_eq b n) hl ω

private lemma measurableSet_DPathGridCount_gt (b : ℝ≥0) (n m : ℕ) (r : ℝ) :
    MeasurableSet {g : D (b : ℝ) ℝ | m < DPathGridCount b g n r} := by
  by_cases hmn : m < gridN n
  · have hz : ∀ l, Measurable (fun g : D (b : ℝ) ℝ =>
        gridZ g b.coe_nonneg (gridDelta b n : ℝ) (gridDelta b n).coe_nonneg l) :=
      fun l => measurable_gridZ b.coe_nonneg (gridDelta b n : ℝ) (gridDelta b n).coe_nonneg l
    have hset : {g : D (b : ℝ) ℝ | m < DPathGridCount b g n r} =
        {g : D (b : ℝ) ℝ |
          gridTau (fun l => gridZ g b.coe_nonneg (gridDelta b n : ℝ)
            (gridDelta b n).coe_nonneg l) (gridN n) r m < gridN n} := by
      ext g
      simp only [Set.mem_ofPred_eq, DPathGridCount]
      exact (gridCount_lt_iff (gridZ g b.coe_nonneg (gridDelta b n : ℝ)
        (gridDelta b n).coe_nonneg) (gridN n) r hmn).symm
    rw [hset]
    exact measurableSet_gridTau_lt hz (gridN n) r m
  · have hset : {g : D (b : ℝ) ℝ | m < DPathGridCount b g n r} = ∅ := by
      ext g
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hle := gridCount_le_N (gridZ g b.coe_nonneg (gridDelta b n : ℝ)
        (gridDelta b n).coe_nonneg) (gridN n) r
      unfold DPathGridCount at h
      omega
    rw [hset]
    exact MeasurableSet.empty

private lemma measurableSet_eventually_DPathGridCount_gt (b : ℝ≥0) (m : ℕ) (r : ℝ) :
    MeasurableSet {g : D (b : ℝ) ℝ | ∀ᶠ n in atTop, m < DPathGridCount b g n r} := by
  have hset : {g : D (b : ℝ) ℝ | ∀ᶠ n in atTop, m < DPathGridCount b g n r} =
      ⋃ k : ℕ, ⋂ n : ℕ, {g : D (b : ℝ) ℝ | k ≤ n → m < DPathGridCount b g n r} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Filter.eventually_atTop]
  rw [hset]
  apply MeasurableSet.iUnion
  intro k
  apply MeasurableSet.iInter
  intro n
  by_cases hkn : k ≤ n
  · have hsetn : {g : D (b : ℝ) ℝ | k ≤ n → m < DPathGridCount b g n r} =
        {g : D (b : ℝ) ℝ | m < DPathGridCount b g n r} := by
      ext g
      simp [hkn]
    rw [hsetn]
    exact measurableSet_DPathGridCount_gt b n m r
  · have hsetn : {g : D (b : ℝ) ℝ | k ≤ n → m < DPathGridCount b g n r} = Set.univ := by
      ext g
      simp [hkn]
    rw [hsetn]
    exact MeasurableSet.univ

/-- Markov's inequality bounds the probability that a dyadic grid has more than `m` exit
intervals by `48 max C0 1 G r / m`, given a maximal bound at threshold `r`. -/
private lemma prob_restrict_Ak_le_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (C0 : ℝ) (G : ℝ → ℝ) (hC0pos : 0 < C0)
    {b : ℝ≥0} (hb : 0 < b) (hb1 : b ≤ 1) {r h : ℝ} (hhpos : 0 < h)
    (hh_le_one : h ≤ 1) (hGge1 : 1 ≤ G r) (hCh : C0 * h * G r ≤ 1 / 2)
    (hC0T : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ (t : ℝ≥0),
      P {ω | ∃ u ≤ t, r < |DLoc.eval u (Y ω)|} ≤
        ENNReal.ofReal (C0 * (t : ℝ) * G r))
    (m : ℕ) (hm : 0 < m) (k : ℕ) (hδle : (gridDelta b k : ℝ) ≤ h / 2) :
    P.real {ω | DLoc.restrict b (X ω) ∈
      {g : D (b : ℝ) ℝ | ∀ n, k ≤ n → m < DPathGridCount b g n r}} ≤
      6 / h / (m : ℝ) := by
  let N : ℕ := gridN k
  have hNpos : 0 < N := gridN_pos k
  let δ : ℝ≥0 := gridDelta b k
  have hNδ : (N : ℝ) * (δ : ℝ) = (b : ℝ) := by
    dsimp [N, δ]
    exact gridDelta_mul_eq b k
  have hδpos : 0 < (δ : ℝ) := by
    have hcast : (δ : ℝ) = (b : ℝ) / (N : ℝ) := by
      simp only [δ, gridDelta, N, gridN, NNReal.coe_div]
      push_cast
      norm_num
    rw [hcast]
    positivity
  have hGpos : 0 < G r := lt_of_lt_of_le zero_lt_one hGge1
  let H : ℝ := G r
  have hH0 : 0 ≤ H := hGpos.le
  let zX : ℕ → Ω → ℝ := fun l ω =>
    DLoc.eval ((l + 1) • δ) (X ω) - DLoc.eval (l • δ) (X ω)
  have hzXmeas : ∀ l, Measurable (zX l) := by
    intro l
    exact ((DLoc.measurable_eval ((l + 1) • δ)).comp hX.measurable).sub
      ((DLoc.measurable_eval (l • δ)).comp hX.measurable)
  have hzXindep : iIndepFun zX P := by
    have hmono : Monotone (fun l : ℕ => l • δ) := by
      intro a b hab
      exact nsmul_le_nsmul_left δ.coe_nonneg hab
    have h0 := hX.indep.nat (t := fun l : ℕ => l • δ) hmono
    simpa only [zX] using h0
  let q : ℝ := h / (δ : ℝ)
  let K : ℕ := Nat.floor q
  have hqpos : 0 < q := div_pos hhpos hδpos
  have hK_le_floor : (K : ℝ) ≤ q := Nat.floor_le hqpos.le
  have hK_gt_pred : q < (K : ℝ) + 1 := Nat.lt_floor_add_one q
  have hq_ge1 : 1 ≤ q := by
    dsimp [q]
    rw [le_div_iff₀ hδpos]
    nlinarith [hδle, hhpos]
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one
    (Nat.le_floor (by simpa using hq_ge1))
  have hqmul : q * (δ : ℝ) = h := by
    dsimp [q]
    field_simp [ne_of_gt hδpos]
  have hKδ_le : (K : ℝ) * (δ : ℝ) ≤ h := by
    have := mul_le_mul_of_nonneg_right hK_le_floor hδpos.le
    simpa only [hqmul] using this
  have hKδ_gt : h / 2 < (K : ℝ) * (δ : ℝ) := by
    have hlt : (q - 1) * (δ : ℝ) < (K : ℝ) * (δ : ℝ) := by
      apply mul_lt_mul_of_pos_right _ hδpos
      linarith
    have hqm1 : (q - 1) * (δ : ℝ) = h - (δ : ℝ) := by
      rw [sub_mul, hqmul, one_mul]
    rw [hqm1] at hlt
    linarith
  have hblock : ∀ i < N, (1 / 2 : ℝ) ≤ P.real (noExit zX i (min K (N - i)) r) := by
    intro i _hiN
    have hLδ_le : ((min K (N - i) : ℕ) : ℝ) * (δ : ℝ) ≤ h := by
      have hleK : ((min K (N - i) : ℕ) : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast Nat.min_le_left K (N - i)
      exact (mul_le_mul_of_nonneg_right hleK hδpos.le).trans hKδ_le
    have hbound : C0 * (((min K (N - i) : ℕ) : ℝ) * (δ : ℝ)) * H ≤ 1 / 2 := by
      have h1 : C0 * (((min K (N - i) : ℕ) : ℝ) * (δ : ℝ)) ≤ C0 * h :=
        mul_le_mul_of_nonneg_left hLδ_le hC0pos.le
      have h2 : C0 * (((min K (N - i) : ℕ) : ℝ) * (δ : ℝ)) * H ≤ (C0 * h) * H :=
        mul_le_mul_of_nonneg_right h1 hH0
      have h4 : (C0 * h) * H = C0 * h * G r := rfl
      rw [h4] at h2
      exact h2.trans hCh
    have hhalf := noExit_levy_prob_ge_half_of_bound hT hX C0 G i (min K (N - i)) δ r h
      hC0T hH0 hC0pos.le hLδ_le hbound
    rw [noExit_levy_eq]
    exact hhalf
  have hint_le := expected_gridCount_le (z := zX) hzXmeas hzXindep (N := N) (r := r)
    (K := K) hKpos hblock
  have hNK_le : (N : ℝ) / (K : ℝ) ≤ 2 * (b : ℝ) / h := by
    have hKδpos : 0 < (K : ℝ) * (δ : ℝ) := mul_pos (by exact_mod_cast hKpos) hδpos
    have hratio_eq : (N : ℝ) / (K : ℝ) = (b : ℝ) / ((K : ℝ) * (δ : ℝ)) := by
      calc
        (N : ℝ) / (K : ℝ) = ((N : ℝ) * (δ : ℝ)) / ((K : ℝ) * (δ : ℝ)) := by
          field_simp [ne_of_gt hKpos, ne_of_gt hδpos]
        _ = (b : ℝ) / ((K : ℝ) * (δ : ℝ)) := by rw [hNδ]
    rw [hratio_eq]
    have hle : (b : ℝ) / ((K : ℝ) * (δ : ℝ)) ≤ (b : ℝ) / (h / 2) :=
      div_le_div_of_nonneg_left b.coe_nonneg (by positivity : 0 < h / 2) hKδ_gt.le
    have hdiv : (b : ℝ) / (h / 2) = 2 * (b : ℝ) / h := by
      field_simp [ne_of_gt hhpos]
    simpa only [hdiv] using hle
  have hNK_le' : (N : ℝ) / (K : ℝ) ≤ 2 / h := by
    have hb1R : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
    have h2b : 2 * (b : ℝ) / h ≤ 2 / h := by
      have hnum : 2 * (b : ℝ) ≤ 2 := by nlinarith [hb1R]
      exact div_le_div_of_nonneg_right hnum hhpos.le
    exact hNK_le.trans h2b
  have h1h : 1 ≤ 1 / h := by
    rw [le_div_iff₀ hhpos]
    linarith [hh_le_one]
  have hmid : 2 * (1 + (N : ℝ) / (K : ℝ)) ≤ 6 / h := by
    have hA : 2 * (1 + (N : ℝ) / (K : ℝ)) ≤ 2 * (1 + 2 / h) := by
      have hadd : 1 + (N : ℝ) / (K : ℝ) ≤ 1 + 2 / h := by
        simpa [add_comm, add_left_comm, add_assoc] using add_le_add_left hNK_le' (1 : ℝ)
      exact mul_le_mul_of_nonneg_left hadd (by norm_num)
    have hB : 2 * (1 + 2 / h) ≤ 6 / h := by
      have h2 : 2 / h = 2 * (1 / h) := by ring
      have h6 : 6 / h = 6 * (1 / h) := by ring
      rw [h2, h6]
      linarith [h1h]
    exact hA.trans hB
  have hIntIntegrable := integrable_gridCount_real (P := P) (z := zX) hzXmeas N r
  have hIntNonneg : 0 ≤ᵐ[P] (fun ω => (gridCount (fun l => zX l ω) N r : ℝ)) :=
    Eventually.of_forall (fun _ => Nat.cast_nonneg _)
  have hmark := mul_meas_ge_le_integral_of_nonneg hIntNonneg hIntIntegrable ((m : ℝ) + 1)
  let E : Set Ω := {ω | m < gridCount (fun l => zX l ω) N r}
  have hEeq : {ω | (m : ℝ) + 1 ≤ (gridCount (fun l => zX l ω) N r : ℝ)} = E := by
    ext ω
    simp only [Set.mem_ofPred_eq, E]
    constructor
    · intro h
      by_contra hlt
      have hJle : gridCount (fun l => zX l ω) N r ≤ m := Nat.le_of_not_gt hlt
      have hJreal : (gridCount (fun l => zX l ω) N r : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast hJle
      linarith
    · intro h
      have hle : m + 1 ≤ gridCount (fun l => zX l ω) N r := Nat.succ_le_of_lt h
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [← hcast]
      exact_mod_cast hle
  have hmark' : ((m : ℝ) + 1) * P.real E ≤ 6 / h := by
    rw [hEeq] at hmark
    exact hmark.trans (hint_le.trans hmid)
  have hEbound : P.real E ≤ 6 / h / (m : ℝ) := by
    have hposm : 0 < (m : ℝ) := by exact_mod_cast hm
    have hdenpos : 0 < (m : ℝ) + 1 := by positivity
    have hnum_nonneg : 0 ≤ 6 / h := div_nonneg (by norm_num) hhpos.le
    have hle1 : P.real E ≤ (6 / h) / ((m : ℝ) + 1) := by
      rw [le_div_iff₀ hdenpos]
      simpa [mul_comm] using hmark'
    have hle2 : (6 / h) / ((m : ℝ) + 1) ≤ (6 / h) / (m : ℝ) :=
      div_le_div_of_nonneg_left hnum_nonneg hposm
        (by linarith : (m : ℝ) ≤ (m : ℝ) + 1)
    exact hle1.trans hle2
  have hsubset : {ω | DLoc.restrict b (X ω) ∈
      {g : D (b : ℝ) ℝ | ∀ n, k ≤ n → m < DPathGridCount b g n r}} ⊆ E := by
    intro ω hω
    have hk' : m < DPathGridCount b (DLoc.restrict b (X ω)) k r := hω k le_rfl
    dsimp [E]
    rwa [DPathGridCount_restrict_eq b hb X k r ω] at hk'
  exact (measureReal_mono hsubset (measure_ne_top P _)).trans hEbound

private lemma prob_restrict_Ak_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (C0 : ℝ) (hC0pos : 0 < C0)
    (hC0T : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ (t : ℝ≥0) {x : ℝ}, 0 < x →
      P {ω | ∃ u ≤ t, x < |DLoc.eval u (Y ω)|} ≤
        ENNReal.ofReal (C0 * (t : ℝ) * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹)))
    {b : ℝ≥0} (hb : 0 < b) (hb1 : b ≤ 1) {r h c : ℝ} (hr : 0 < r) (hhpos : 0 < h)
    (hh_le_one : h ≤ 1) (hcpos : 0 < c)
    (hcdef : c = 1 / (8 * max C0 1)) (hhdef : h = c / T.psi r⁻¹) (hC0c : C0 * c ≤ 1 / 8)
    (hpsi_ge1 : 1 ≤ T.psi r⁻¹) (_hdrift : 2 * max T.d 0 * r⁻¹ ≤ T.psi r⁻¹)
    (m : ℕ) (hm : 0 < m) (k : ℕ) (hδle : (gridDelta b k : ℝ) ≤ h / 2) :
    P.real {ω | DLoc.restrict b (X ω) ∈
      {g : D (b : ℝ) ℝ | ∀ n, k ≤ n → m < DPathGridCount b g n r}} ≤
      (48 * max C0 1 * T.psi r⁻¹) / (m : ℝ) := by
  let G : ℝ → ℝ := fun x => 2 * max T.d 0 * x⁻¹ + T.psi x⁻¹
  have hpsi_pos : 0 < T.psi r⁻¹ := lt_of_lt_of_le zero_lt_one hpsi_ge1
  have hMne : (max C0 1 : ℝ) ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (le_max_right C0 1)).ne'
  have hnonneg : 0 ≤ 2 * max T.d 0 * r⁻¹ :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right T.d 0)) (inv_nonneg.mpr hr.le)
  have hGge1 : 1 ≤ G r := by
    dsimp [G]
    linarith
  have hCh : C0 * h * G r ≤ 1 / 2 := by
    have hHle : G r ≤ 2 * T.psi r⁻¹ := by
      dsimp [G]
      linarith
    have h1 : C0 * h * G r ≤ C0 * h * (2 * T.psi r⁻¹) :=
      mul_le_mul_of_nonneg_left hHle (mul_nonneg hC0pos.le hhpos.le)
    have h2 : C0 * h * (2 * T.psi r⁻¹) = 2 * C0 * c := by
      rw [hhdef]
      field_simp [hpsi_pos.ne']
    nlinarith [h1, h2, hC0c]
  have hC0T' : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ (t : ℝ≥0),
      P {ω | ∃ u ≤ t, r < |DLoc.eval u (Y ω)|} ≤
        ENNReal.ofReal (C0 * (t : ℝ) * G r) := by
    intro Y hY t
    simpa only [G] using hC0T hY t hr
  have hbound := prob_restrict_Ak_le_of_bound hT hX C0 G hC0pos hb hb1 hhpos hh_le_one
    hGge1 hCh hC0T' m hm k hδle
  have hrew : 6 / h / (m : ℝ) = (48 * max C0 1 * T.psi r⁻¹) / (m : ℝ) := by
    rw [hhdef, hcdef]
    field_simp [hpsi_pos.ne', hMne]
    norm_num
  rwa [hrew] at hbound

private lemma dyadic_grid_pow {b x : ℝ} {k p n : ℕ} (hkn : k ≤ n) (hp : p ≤ 2 ^ k)
    (hx : x = (p : ℝ) * b / (2 ^ k : ℝ)) :
    ∃ q : ℕ, q ≤ 2 ^ n ∧ x = (q : ℝ) * b / (2 ^ n : ℝ) := by
  refine ⟨p * 2 ^ (n - k), ?_, ?_⟩
  · have hpow : (2 : ℕ) ^ k * 2 ^ (n - k) = 2 ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [← hpow]
    exact Nat.mul_le_mul_right _ hp
  · rw [hx]
    push_cast
    have hpowR : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    rw [hpowR]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    have h2nk : (2 : ℝ) ^ (n - k) ≠ 0 := by positivity
    field_simp [h2k, h2nk]

private lemma exists_dyadic_between {b α β : ℝ} (hb : 0 < b) (hα0 : 0 ≤ α) (hαβ : α < β)
    (hβb : β ≤ b) :
    ∃ k p : ℕ, p ≤ 2 ^ k ∧ α < (p : ℝ) * b / (2 ^ k : ℝ) ∧
      (p : ℝ) * b / (2 ^ k : ℝ) < β := by
  have hβdiff : 0 < β - α := sub_pos.mpr hαβ
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hev := hpow.eventually (eventually_gt_atTop (b / (β - α)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  let k : ℕ := K + 1
  have hk : b / (β - α) < (2 : ℝ) ^ k := hK k (by omega)
  let step : ℝ := b / (2 : ℝ) ^ k
  have hpowpos : 0 < (2 : ℝ) ^ k := by positivity
  have hsteppos : 0 < step := div_pos hb hpowpos
  have hsteplt : step < β - α := by
    dsimp [step]
    rw [div_lt_iff₀ hpowpos]
    have htmp := (div_lt_iff₀ hβdiff).mp hk
    nlinarith
  let q : ℝ := α / step
  have hq_nonneg : 0 ≤ q := div_nonneg hα0 hsteppos.le
  let p : ℕ := Nat.floor q + 1
  have hq_lt_p : q < (p : ℝ) := by
    dsimp [p]
    exact_mod_cast Nat.lt_floor_add_one q
  have hp_le : (p : ℝ) ≤ q + 1 := by
    dsimp [p]
    have hf : ((Nat.floor q : ℕ) : ℝ) ≤ q := Nat.floor_le hq_nonneg
    push_cast
    linarith
  have hx_gt : α < (p : ℝ) * b / (2 : ℝ) ^ k := by
    have hqmul : q * step = α := by
      dsimp [q]
      field_simp [ne_of_gt hsteppos]
    have hlt := mul_lt_mul_of_pos_right hq_lt_p hsteppos
    rw [hqmul] at hlt
    dsimp [step] at hlt
    have hrew : (p : ℝ) * b / (2 : ℝ) ^ k = (p : ℝ) * (b / (2 : ℝ) ^ k) := by ring
    rw [hrew]
    exact hlt
  have hx_lt : (p : ℝ) * b / (2 : ℝ) ^ k < β := by
    have hrew : (p : ℝ) * b / (2 : ℝ) ^ k = (p : ℝ) * step := by
      dsimp [step]
      ring
    rw [hrew]
    have hle : (p : ℝ) * step ≤ (q + 1) * step :=
      mul_le_mul_of_nonneg_right hp_le hsteppos.le
    have hqmul : q * step = α := by
      dsimp [q]
      field_simp [ne_of_gt hsteppos]
    have hq1 : (q + 1) * step = α + step := by
      rw [add_mul, one_mul, hqmul]
    have hfinal : α + step < β := by linarith
    exact hle.trans_lt (hq1 ▸ hfinal)
  have hp_le_pow : p ≤ 2 ^ k := by
    have hltb : (p : ℝ) * b / (2 : ℝ) ^ k < b := hx_lt.trans_le hβb
    have hrew : (p : ℝ) * b / (2 : ℝ) ^ k = (p : ℝ) / (2 : ℝ) ^ k * b := by ring
    rw [hrew] at hltb
    have hltb' : (p : ℝ) / (2 : ℝ) ^ k * b < 1 * b := by simpa using hltb
    have hratio : (p : ℝ) / (2 : ℝ) ^ k < 1 := (mul_lt_mul_iff_left₀ hb).mp hltb' 
    have hplt : (p : ℝ) < (2 : ℝ) ^ k := by
      have := (div_lt_one hpowpos).mp hratio
      exact this
    exact_mod_cast le_of_lt hplt
  refine ⟨k, p, hp_le_pow, hx_gt, hx_lt⟩

private def DyadicSet (b x : ℝ) : Prop :=
  ∃ k p : ℕ, p ≤ 2 ^ k ∧ x = (p : ℝ) * b / (2 ^ k : ℝ)

private lemma exists_grid_breaks_limit (b : ℝ≥0) (hb : 0 < b) (hb1 : b ≤ 1)
    (g : D (b : ℝ) ℝ) (r : ℝ) (hr : 0 ≤ r) (m : ℕ) (_hm : 0 < m)
    (hfreq : ∃ᶠ n in atTop, DPathGridCount b g n r ≤ m) :
    ∃ τ : ℕ → ℝ, Monotone τ ∧ τ 0 = 0 ∧ τ m = (b : ℝ) ∧
      ∀ i < m, ∀ s t : Icc (0 : ℝ) (b : ℝ),
        τ i < (s : ℝ) → (s : ℝ) < τ (i + 1) → DyadicSet (b : ℝ) (s : ℝ) →
        τ i < (t : ℝ) → (t : ℝ) < τ (i + 1) → DyadicSet (b : ℝ) (t : ℝ) →
        |g s - g t| ≤ 2 * r := by
  classical
  obtain ⟨seq, hseq_mono, hseq_good⟩ := extraction_of_frequently_atTop hfreq
  have hb1R : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
  let Nk : ℕ → ℕ := fun k => gridN (seq k)
  let δk : ℕ → ℝ≥0 := fun k => gridDelta b (seq k)
  have hNδ : ∀ k, (Nk k : ℝ) * (δk k : ℝ) = (b : ℝ) := by
    intro k
    dsimp [Nk, δk]
    exact gridDelta_mul_eq b (seq k)
  have hδ_nonneg : ∀ k, 0 ≤ (δk k : ℝ) := fun k => (δk k).coe_nonneg
  let v : ℕ → Fin (m + 1) → ℝ := fun k i =>
    (gridBreak (gridZ g b.coe_nonneg (δk k : ℝ) (δk k).coe_nonneg) (Nk k) r i.1 : ℝ) *
      (δk k : ℝ)
  have hv_nonneg : ∀ k i, 0 ≤ v k i := by
    intro k i
    dsimp [v]
    exact mul_nonneg (Nat.cast_nonneg _) (hδ_nonneg k)
  have hv_le_b : ∀ k i, v k i ≤ (b : ℝ) := by
    intro k i
    dsimp [v]
    have hleN : (gridBreak (gridZ g b.coe_nonneg (δk k : ℝ) (δk k).coe_nonneg)
        (Nk k) r i.1 : ℕ) ≤ Nk k := min_le_right _ _
    have hcast : ((gridBreak (gridZ g b.coe_nonneg (δk k : ℝ) (δk k).coe_nonneg)
        (Nk k) r i.1 : ℕ) : ℝ) ≤ (Nk k : ℝ) := by exact_mod_cast hleN
    calc
      ((gridBreak (gridZ g b.coe_nonneg (δk k : ℝ) (δk k).coe_nonneg)
          (Nk k) r i.1 : ℕ) : ℝ) * (δk k : ℝ)
          ≤ (Nk k : ℝ) * (δk k : ℝ) :=
        mul_le_mul_of_nonneg_right hcast (hδ_nonneg k)
      _ = (b : ℝ) := hNδ k
  let cube : Set (Fin (m + 1) → ℝ) := Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)
  have hcube : IsCompact cube := isCompact_univ_pi (fun _ => isCompact_Icc)
  have hv_cube : ∀ k, v k ∈ cube := by
    intro k i _
    exact ⟨hv_nonneg k i, (hv_le_b k i).trans hb1R⟩
  obtain ⟨a, _ha_cube, ψ, hψ_mono, hψ_tend⟩ := hcube.tendsto_subseq hv_cube
  have hcoord_tend : ∀ i : Fin (m + 1),
      Tendsto (fun k => v (ψ k) i) atTop (𝓝 (a i)) := by
    intro i
    exact ((continuous_apply i).tendsto a).comp hψ_tend
  have ha_nonneg : ∀ i, 0 ≤ a i := by
    intro i
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hcoord_tend i)
      (fun k => hv_nonneg (ψ k) i)
  have ha_le_b : ∀ i, a i ≤ (b : ℝ) := by
    intro i
    exact le_of_tendsto_of_tendsto' (hcoord_tend i) tendsto_const_nhds
      (fun k => hv_le_b (ψ k) i)
  have ha_mono : Monotone a := by
    intro i j hij
    exact le_of_tendsto_of_tendsto (hcoord_tend i) (hcoord_tend j)
      (Eventually.of_forall fun k => by
        dsimp [v]
        apply mul_le_mul_of_nonneg_right _ (hδ_nonneg (ψ k))
        exact_mod_cast gridBreak_mono
          (gridZ g b.coe_nonneg (δk (ψ k) : ℝ) (δk (ψ k)).coe_nonneg) (Nk (ψ k)) r hij)
  have hzero_fun : ∀ k, v (ψ k) ⟨0, Nat.succ_pos m⟩ = 0 := by
    intro k
    dsimp [v]
    rw [gridBreak_zero]
    simp
  have ha0 : a ⟨0, Nat.succ_pos m⟩ = 0 := by
    have ht := hcoord_tend ⟨0, Nat.succ_pos m⟩
    have ht0 : Tendsto (fun k => v (ψ k) ⟨0, Nat.succ_pos m⟩) atTop (𝓝 (0 : ℝ)) := by
      have hfun : (fun k => v (ψ k) ⟨0, Nat.succ_pos m⟩) = fun _ => (0 : ℝ) := by
        funext k
        exact hzero_fun k
      rw [hfun]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht ht0
  have hlast_fun : ∀ k, v (ψ k) ⟨m, Nat.lt_succ_self m⟩ = (b : ℝ) := by
    intro k
    have hcount : gridCount (gridZ g b.coe_nonneg (δk (ψ k) : ℝ)
        (δk (ψ k)).coe_nonneg) (Nk (ψ k)) r ≤ m := by
      simpa only [DPathGridCount, Nk, δk] using hseq_good (ψ k)
    have hN : gridBreak (gridZ g b.coe_nonneg (δk (ψ k) : ℝ)
        (δk (ψ k)).coe_nonneg) (Nk (ψ k)) r m = Nk (ψ k) :=
      gridBreak_eq_N_of_count_le hcount
    dsimp [v]
    rw [hN]
    exact hNδ (ψ k)
  have ham : a ⟨m, Nat.lt_succ_self m⟩ = (b : ℝ) := by
    have ht := hcoord_tend ⟨m, Nat.lt_succ_self m⟩
    have htb : Tendsto (fun k => v (ψ k) ⟨m, Nat.lt_succ_self m⟩) atTop (𝓝 (b : ℝ)) := by
      have hfun : (fun k => v (ψ k) ⟨m, Nat.lt_succ_self m⟩) = fun _ => (b : ℝ) := by
        funext k
        exact hlast_fun k
      rw [hfun]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique ht htb
  let τ : ℕ → ℝ := fun i =>
    if hi : i ≤ m then a ⟨i, Nat.lt_succ_of_le hi⟩ else (b : ℝ)
  have hτ_mono : Monotone τ := by
    intro i j hij
    by_cases hi : i ≤ m
    · by_cases hj : j ≤ m
      · simp only [τ, hi, hj, dite_true]
        exact ha_mono (show (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (m + 1)) ≤
          ⟨j, Nat.lt_succ_of_le hj⟩ from hij)
      · simp only [τ, hi, hj, dite_true, dite_false]
        exact ha_le_b ⟨i, Nat.lt_succ_of_le hi⟩
    · have hj : ¬ j ≤ m := fun hj => hi (le_trans hij hj)
      simp only [τ, hi, hj, dite_false]
      exact le_rfl
  have hτ0 : τ 0 = 0 := by
    have h0le : 0 ≤ m := Nat.zero_le m
    simp only [τ, h0le, dite_true]
    exact ha0
  have hτm : τ m = (b : ℝ) := by
    simp only [τ, le_refl, dite_true]
    exact ham
  refine ⟨τ, hτ_mono, hτ0, hτm, ?_⟩
  intro i hi s t hsi hsi' hsd hti hti' htd
  obtain ⟨ks, ps, hps, hxs⟩ := hsd
  obtain ⟨kt, pt, hpt, hxt⟩ := htd
  let K0 : ℕ := max ks kt
  have hseq_tend : Tendsto (fun k => seq (ψ k)) atTop atTop :=
    (hseq_mono.comp hψ_mono).tendsto_atTop
  have hi_le_m : i ≤ m := le_of_lt hi
  have hip1_le_m : i + 1 ≤ m := hi
  have h_tend_i : Tendsto
      (fun k => v (ψ k) ⟨i, Nat.lt_succ_of_le hi_le_m⟩) atTop (𝓝 (τ i)) := by
    have h := hcoord_tend ⟨i, Nat.lt_succ_of_le hi_le_m⟩
    simpa only [τ, hi_le_m, dite_true] using h
  have h_tend_ip1 : Tendsto
      (fun k => v (ψ k) ⟨i + 1, Nat.lt_succ_of_le hip1_le_m⟩) atTop (𝓝 (τ (i + 1))) := by
    have h := hcoord_tend ⟨i + 1, Nat.lt_succ_of_le hip1_le_m⟩
    simpa only [τ, hip1_le_m, dite_true] using h
  have hev_seq : ∀ᶠ k in atTop, K0 ≤ seq (ψ k) :=
    hseq_tend.eventually (eventually_ge_atTop K0)
  have hev_s_left : ∀ᶠ k in atTop,
      v (ψ k) ⟨i, Nat.lt_succ_of_le hi_le_m⟩ < (s : ℝ) :=
    h_tend_i.eventually (Iio_mem_nhds hsi)
  have hev_s_right : ∀ᶠ k in atTop,
      (s : ℝ) < v (ψ k) ⟨i + 1, Nat.lt_succ_of_le hip1_le_m⟩ :=
    h_tend_ip1.eventually (Ioi_mem_nhds hsi')
  have hev_t_left : ∀ᶠ k in atTop,
      v (ψ k) ⟨i, Nat.lt_succ_of_le hi_le_m⟩ < (t : ℝ) :=
    h_tend_i.eventually (Iio_mem_nhds hti)
  have hev_t_right : ∀ᶠ k in atTop,
      (t : ℝ) < v (ψ k) ⟨i + 1, Nat.lt_succ_of_le hip1_le_m⟩ :=
    h_tend_ip1.eventually (Ioi_mem_nhds hti')
  have hev_all : ∀ᶠ k in atTop,
      K0 ≤ seq (ψ k) ∧
        v (ψ k) ⟨i, Nat.lt_succ_of_le hi_le_m⟩ < (s : ℝ) ∧
        (s : ℝ) < v (ψ k) ⟨i + 1, Nat.lt_succ_of_le hip1_le_m⟩ ∧
        v (ψ k) ⟨i, Nat.lt_succ_of_le hi_le_m⟩ < (t : ℝ) ∧
        (t : ℝ) < v (ψ k) ⟨i + 1, Nat.lt_succ_of_le hip1_le_m⟩ := by
    filter_upwards [hev_seq, hev_s_left, hev_s_right, hev_t_left, hev_t_right] with k h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨k, hk0, hsk_l, hsk_r, htk_l, htk_r⟩ := hev_all.exists
  let n : ℕ := seq (ψ k)
  let N : ℕ := gridN n
  let δ : ℝ≥0 := gridDelta b n
  have hNpos : 0 < N := gridN_pos n
  have hδpos : 0 < (δ : ℝ) := by
    rw [gridDelta_coe_eq_div]
    exact div_pos hb (by positivity : (0 : ℝ) < (gridN n : ℝ))
  have hks_n : ks ≤ n := le_trans (le_max_left ks kt) hk0
  have hkt_n : kt ≤ n := le_trans (le_max_right ks kt) hk0
  obtain ⟨qs, hqs_le, hqs_eq⟩ := dyadic_grid_pow hks_n hps hxs
  obtain ⟨qt, hqt_le, hqt_eq⟩ := dyadic_grid_pow hkt_n hpt hxt
  have hNcast : (N : ℝ) = (2 : ℝ) ^ n := by
    simp only [N, gridN, Nat.cast_pow, Nat.cast_ofNat]
  have hs_grid : (s : ℝ) = (qs : ℝ) * (δ : ℝ) := by
    rw [hqs_eq, gridDelta_coe_eq_div]
    simp only [gridN, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have ht_grid : (t : ℝ) = (qt : ℝ) * (δ : ℝ) := by
    rw [hqt_eq, gridDelta_coe_eq_div]
    simp only [gridN, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hval_s : gridVal g b.coe_nonneg (δ : ℝ) δ.coe_nonneg qs = g s := by
    have hmin : min ((qs : ℝ) * (δ : ℝ)) (b : ℝ) = (s : ℝ) := by
      rw [← hs_grid]
      exact min_eq_left s.2.2
    unfold gridVal
    simp only [hmin]
  have hval_t : gridVal g b.coe_nonneg (δ : ℝ) δ.coe_nonneg qt = g t := by
    have hmin : min ((qt : ℝ) * (δ : ℝ)) (b : ℝ) = (t : ℝ) := by
      rw [← ht_grid]
      exact min_eq_left t.2.2
    unfold gridVal
    simp only [hmin]
  have hδpos' : 0 < (gridDelta b n : ℝ) := by simpa only [δ] using hδpos
  have hv_eq_break : ∀ i : Fin (m + 1),
      v (ψ k) i = ((gridBreak (gridZ g b.coe_nonneg (δ : ℝ) δ.coe_nonneg) (Nk (ψ k)) r i.1 : ℕ) : ℝ) *
        (δ : ℝ) := by
    intro i
    rfl
  have hbreak_lt_s : (gridBreak (gridZ g b.coe_nonneg (δ : ℝ) δ.coe_nonneg)
      (Nk (ψ k)) r i : ℕ) < qs := by
    have hlt : ((gridBreak (gridZ g b.coe_nonneg (δ : ℝ) δ.coe_nonneg)
        (Nk (ψ k)) r i : ℕ) : ℝ) * (δ : ℝ) < (qs : ℝ) * (δ : ℝ) := by
      simpa only [v, δ, Nk, n, hs_grid] using hsk_l
    exact_mod_cast (lt_of_mul_lt_mul_right hlt hδpos'.le)
  have hq_lt_break : qs < (gridBreak (gridZ g b.coe_nonneg (δ : ℝ) δ.coe_nonneg)
      (Nk (ψ k)) r (i + 1) : ℕ) := by
    have hlt : (qs : ℝ) * (δ : ℝ) <
        ((gridBreak (gridZ g b.coe_nonneg (δ : ℝ) δ.coe_nonneg)
          (Nk (ψ k)) r (i + 1) : ℕ) : ℝ) * (δ : ℝ) := by
      simpa only [v, δ, Nk, n, hs_grid] using hsk_r
    exact_mod_cast (lt_of_mul_lt_mul_right hlt hδpos'.le)
  have hbreak_lt_t : (gridBreak (gridZ g b.coe_nonneg (δ : ℝ) δ.coe_nonneg)
      (Nk (ψ k)) r i : ℕ) < qt := by
    have hlt : ((gridBreak (gridZ g b.coe_nonneg (δ : ℝ) δ.coe_nonneg)
        (Nk (ψ k)) r i : ℕ) : ℝ) * (δ : ℝ) < (qt : ℝ) * (δ : ℝ) := by
      simpa only [v, δ, Nk, n, ht_grid] using htk_l
    exact_mod_cast (lt_of_mul_lt_mul_right hlt hδpos'.le)
  have hqt_lt_break : qt < (gridBreak (gridZ g b.coe_nonneg (δ : ℝ) δ.coe_nonneg)
      (Nk (ψ k)) r (i + 1) : ℕ) := by
    have hlt : (qt : ℝ) * (δ : ℝ) <
        ((gridBreak (gridZ g b.coe_nonneg (δ : ℝ) δ.coe_nonneg)
          (Nk (ψ k)) r (i + 1) : ℕ) : ℝ) * (δ : ℝ) := by
      simpa only [v, δ, Nk, n, ht_grid] using htk_r
    exact_mod_cast (lt_of_mul_lt_mul_right hlt hδpos'.le)
  have hNδ' : (N : ℝ) * (δ : ℝ) = (b : ℝ) := by
    dsimp [N, δ]
    exact gridDelta_mul_eq b n
  have hpair : |gridVal g b.coe_nonneg (δ : ℝ) δ.coe_nonneg qs -
      gridVal g b.coe_nonneg (δ : ℝ) δ.coe_nonneg qt| ≤ 2 * r :=
    gridVal_pair_bound (g := g) (hb0 := b.coe_nonneg) (hδ := δ.coe_nonneg) (N := N)
      (r := r) (hr := hr) (i := i) (p := qs) (q := qt)
      (by exact_mod_cast hqs_le) (by exact_mod_cast hqt_le)
      (by exact_mod_cast le_of_lt hbreak_lt_s) (by exact_mod_cast hq_lt_break)
      (by exact_mod_cast le_of_lt hbreak_lt_t) (by exact_mod_cast hqt_lt_break)
  rw [hval_s, hval_t] at hpair
  exact hpair

/-- `[0, b)` is a union of `m` successive half-open intervals on each of which the oscillation of
the path is at most `2 r`. -/
def OscCover {b : ℝ} (g : D b ℝ) (r : ℝ) (m : ℕ) : Prop :=
  ∃ τ : ℕ → ℝ, Monotone τ ∧ τ 0 = 0 ∧ τ m = b ∧
    ∀ i < m, ∀ s t : Icc (0 : ℝ) b, (s : ℝ) ∈ Ico (τ i) (τ (i + 1)) →
      (t : ℝ) ∈ Ico (τ i) (τ (i + 1)) → |g s - g t| ≤ 2 * r

private lemma oscCover_of_grid_breaks (b : ℝ≥0) (hb : 0 < b)
    (g : D (b : ℝ) ℝ) (r : ℝ) (hr : 0 ≤ r) (m : ℕ)
    {τ : ℕ → ℝ} (hτ_mono : Monotone τ) (hτ0 : τ 0 = 0) (hτm : τ m = (b : ℝ))
    (hdyad : ∀ i < m, ∀ s t : Icc (0 : ℝ) (b : ℝ),
      τ i < (s : ℝ) → (s : ℝ) < τ (i + 1) → DyadicSet (b : ℝ) (s : ℝ) →
      τ i < (t : ℝ) → (t : ℝ) < τ (i + 1) → DyadicSet (b : ℝ) (t : ℝ) →
      |g s - g t| ≤ 2 * r) :
    OscCover g r m := by
  classical
  refine ⟨τ, hτ_mono, hτ0, hτm, ?_⟩
  intro i hi s t hsi hti
  have hτ_le_b : τ (i + 1) ≤ (b : ℝ) := by
    rw [← hτm]
    exact hτ_mono (by omega : i + 1 ≤ m)
  have hτ_nonneg : 0 ≤ τ i := by
    rw [← hτ0]
    exact hτ_mono (Nat.zero_le i)
  have approximate : ∀ (x : Icc (0 : ℝ) (b : ℝ)),
      τ i ≤ (x : ℝ) → (x : ℝ) < τ (i + 1) →
      ∃ q : ℕ → Icc (0 : ℝ) (b : ℝ),
        (∀ k, τ i < (q k : ℝ) ∧ (q k : ℝ) < τ (i + 1) ∧
          DyadicSet (b : ℝ) (q k : ℝ) ∧ (x : ℝ) < (q k : ℝ)) ∧
        Tendsto (fun k => g (q k)) atTop (𝓝 (g x)) := by
    intro x hxlo hxhi
    have hchoice : ∀ k : ℕ, ∃ y : ℝ,
        (x : ℝ) < y ∧ y < τ (i + 1) ∧ DyadicSet (b : ℝ) y ∧
          y < (x : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹ := by
      intro k
      let β : ℝ := min ((x : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹) (((x : ℝ) + τ (i + 1)) / 2)
      have hmid_gt : (x : ℝ) < ((x : ℝ) + τ (i + 1)) / 2 := by linarith
      have hmid_lt : ((x : ℝ) + τ (i + 1)) / 2 < τ (i + 1) := by linarith
      have hinvpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ := by positivity
      have hβ_gt : (x : ℝ) < β := lt_min (by linarith) hmid_gt
      have hβ_le_b : β ≤ (b : ℝ) :=
        (min_le_right _ _).trans (le_of_lt (lt_of_lt_of_le hmid_lt hτ_le_b))
      obtain ⟨k', p, hp, hgt, hlt⟩ :=
        exists_dyadic_between hb x.2.1 hβ_gt hβ_le_b
      refine ⟨(p : ℝ) * (b : ℝ) / (2 ^ k' : ℝ), hgt, ?_, ⟨k', p, hp, rfl⟩, ?_⟩
      · exact lt_of_lt_of_le hlt ((min_le_right _ _).trans (le_of_lt hmid_lt))
      · exact lt_of_lt_of_le hlt (min_le_left _ _)
    let qval : ℕ → ℝ := fun k => Classical.choose (hchoice k)
    have hqval_spec : ∀ k, (x : ℝ) < qval k ∧ qval k < τ (i + 1) ∧
        DyadicSet (b : ℝ) (qval k) ∧ qval k < (x : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹ :=
      fun k => Classical.choose_spec (hchoice k)
    let q : ℕ → Icc (0 : ℝ) (b : ℝ) := fun k =>
      ⟨qval k, le_of_lt (lt_of_le_of_lt x.2.1 (hqval_spec k).1),
        le_of_lt (lt_of_lt_of_le (hqval_spec k).2.1 hτ_le_b)⟩
    have hq_tend : Tendsto qval atTop (𝓝 (x : ℝ)) := by
      have hnat : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) atTop atTop := by
        simpa [Nat.cast_add, Nat.cast_one] using
          tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hnat
      have hupper : Tendsto (fun k : ℕ => (x : ℝ) + ((k + 1 : ℕ) : ℝ)⁻¹) atTop
          (𝓝 ((x : ℝ) + 0)) := tendsto_const_nhds.add hinv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hupper)
        (fun k => le_of_lt (hqval_spec k).1)
        (fun k => le_of_lt (hqval_spec k).2.2.2)
    have hq_sub_tend : Tendsto q atTop (𝓝 x) := tendsto_subtype_rng.mpr hq_tend
    have hq_within : Tendsto q atTop (𝓝[Ioi x] x) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨hq_sub_tend, Eventually.of_forall fun k => ?_⟩
      exact (hqval_spec k).1
    have hg_tend : Tendsto (fun k => g (q k)) atTop (𝓝 (g x)) :=
      ((isCadlag g).isRightContinuous x).tendsto.comp hq_within
    refine ⟨q, ?_, hg_tend⟩
    intro k
    exact ⟨lt_of_le_of_lt hxlo (hqval_spec k).1,
      (hqval_spec k).2.1, (hqval_spec k).2.2.1, (hqval_spec k).1⟩
  by_cases hst : (s : ℝ) = (t : ℝ)
  · have hsub : g s = g t := congrArg g (Subtype.ext hst)
    rw [hsub, sub_self, abs_zero]
    linarith
  obtain ⟨qs, hqs, hqs_tend⟩ := approximate s hsi.1 hsi.2
  obtain ⟨qt, hqt, hqt_tend⟩ := approximate t hti.1 hti.2
  have hbound : ∀ k, |g (qs k) - g (qt k)| ≤ 2 * r := by
    intro k
    exact hdyad i hi (qs k) (qt k)
      (hqs k).1 (hqs k).2.1 (hqs k).2.2.1
      (hqt k).1 (hqt k).2.1 (hqt k).2.2.1
  have hlim : Tendsto (fun k => |g (qs k) - g (qt k)|) atTop (𝓝 |g s - g t|) :=
    (hqs_tend.sub hqt_tend).abs
  exact le_of_tendsto hlim (Eventually.of_forall hbound)

/-- If a maximal bound `C0 t G x` holds for every `0 < x ≤ 1`, with `G r ≥ 1` on `0 < r ≤ 1`,
then, up to an event of probability at most `48 max C0 1 G r / m`, the interval `[0, b)` is a
union of `m` intervals on which the process oscillates by at most `2 r`. -/
theorem exists_measure_not_oscCover_le_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc} (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (C0 : ℝ) (hC0pos : 0 < C0) (G : ℝ → ℝ)
    (hC0T : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ (t : ℝ≥0) {x : ℝ}, 0 < x → x ≤ 1 →
      P {ω | ∃ u ≤ t, x < |DLoc.eval u (Y ω)|} ≤
        ENNReal.ofReal (C0 * (t : ℝ) * G x))
    (hGge1 : ∀ r : ℝ, 0 < r → r ≤ 1 → 1 ≤ G r) :
    ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ b : ℝ≥0, 0 < b → b ≤ 1 →
      ∀ m : ℕ, 0 < m → ∃ B : Set (D (b : ℝ) ℝ), MeasurableSet B ∧
        P {ω | DLoc.restrict b (X ω) ∈ B} ≤
          ENNReal.ofReal (48 * max C0 1 * G r / (m : ℝ)) ∧
        ∀ g ∉ B, OscCover g r m := by
  let M : ℝ := max C0 1
  have hMge1 : 1 ≤ M := le_max_right C0 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hMge1
  let c : ℝ := 1 / (8 * M)
  have hcpos : 0 < c := by positivity
  have hc_le_one : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one (by positivity : (0 : ℝ) < 8 * M)]
    nlinarith [hMge1]
  have hC0c : C0 * c ≤ 1 / 8 := by
    have hC0M : C0 ≤ M := le_max_left C0 1
    dsimp [c]
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * M)]
    nlinarith [hMpos, hC0M]
  intro r hr hr_le_one b hb hb1 m hm
  have hGge1r : 1 ≤ G r := hGge1 r hr hr_le_one
  have hGpos : 0 < G r := lt_of_lt_of_le zero_lt_one hGge1r
  let h : ℝ := c / G r
  have hhpos : 0 < h := div_pos hcpos hGpos
  have hh_le_one : h ≤ 1 := by
    have hle_c : h ≤ c := by
      dsimp [h]
      rw [div_le_iff₀ hGpos]
      nlinarith [hcpos, hGge1r]
    exact hle_c.trans hc_le_one
  have hpow2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hev_delta : ∀ᶠ n in atTop, (gridDelta b n : ℝ) ≤ h / 2 := by
    have hthreshold : 0 < 2 * (b : ℝ) / h := by positivity
    filter_upwards [hpow2.eventually (eventually_ge_atTop (2 * (b : ℝ) / h))] with n hn
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hcast : (gridDelta b n : ℝ) = (b : ℝ) / (2 : ℝ) ^ n := by
      simp only [gridDelta, gridN, NNReal.coe_div]
      push_cast
      norm_num
    rw [hcast, div_le_div_iff₀ hpowpos (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_le_mul_of_nonneg_left hn hhpos.le
    field_simp [ne_of_gt hhpos] at hmul
    nlinarith
  rw [Filter.eventually_atTop] at hev_delta
  obtain ⟨n0, hn0⟩ := hev_delta
  let Ak : ℕ → Set (D (b : ℝ) ℝ) := fun k =>
    {g | ∀ n, k ≤ n → m < DPathGridCount b g n r}
  let B : Set (D (b : ℝ) ℝ) := {g | ∀ᶠ n in atTop, m < DPathGridCount b g n r}
  have hB_union : B = ⋃ k : ℕ, Ak k := by
    ext g
    simp only [B, Ak, Set.mem_ofPred_eq, Set.mem_iUnion, Filter.eventually_atTop]
  have hAk_mono : Monotone Ak := by
    intro a b hab g hg n hbn
    exact hg n (le_trans hab hbn)
  have hAk_meas : ∀ k, MeasurableSet (Ak k) := by
    intro k
    have hsetAk : Ak k = ⋂ n : ℕ, {g : D (b : ℝ) ℝ | k ≤ n → m < DPathGridCount b g n r} := by
      ext g
      simp [Ak]
    rw [hsetAk]
    apply MeasurableSet.iInter
    intro n
    by_cases hkn : k ≤ n
    · have hsetn : {g : D (b : ℝ) ℝ | k ≤ n → m < DPathGridCount b g n r} =
          {g : D (b : ℝ) ℝ | m < DPathGridCount b g n r} := by
        ext g
        simp [hkn]
      rw [hsetn]
      exact measurableSet_DPathGridCount_gt b n m r
    · have hsetn : {g : D (b : ℝ) ℝ | k ≤ n → m < DPathGridCount b g n r} = Set.univ := by
        ext g
        simp [hkn]
      rw [hsetn]
      exact MeasurableSet.univ
  have hBmeas : MeasurableSet B := measurableSet_eventually_DPathGridCount_gt b m r
  refine ⟨B, hBmeas, ?_, ?_⟩
  · have hMne : (max C0 1 : ℝ) ≠ 0 :=
      (lt_of_lt_of_le zero_lt_one (le_max_right C0 1)).ne'
    have hhcast : h = 1 / (8 * max C0 1 * G r) := by
      dsimp [h, c]
      rw [div_div]
    have hsix : 6 / h = 48 * max C0 1 * G r := by
      rw [hhcast]
      field_simp [hGpos.ne', hMne]
      norm_num
    have hCh : C0 * h * G r ≤ 1 / 2 := by
      have hhG : h * G r = c := by
        dsimp [h]
        field_simp [hGpos.ne']
      have h4 : C0 * h * G r = C0 * c := by
        rw [mul_assoc, hhG]
      rw [h4]
      nlinarith [hC0c]
    have hC0r : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ (t : ℝ≥0),
        P {ω | ∃ u ≤ t, r < |DLoc.eval u (Y ω)|} ≤
          ENNReal.ofReal (C0 * (t : ℝ) * G r) :=
      fun {Y} hY t => hC0T hY t hr hr_le_one
    have hAk_prob_real : ∀ k ≥ n0,
        P.real {ω | DLoc.restrict b (X ω) ∈ Ak k} ≤
          (48 * max C0 1 * G r) / (m : ℝ) := by
      intro k hk
      have hδle : (gridDelta b k : ℝ) ≤ h / 2 := hn0 k hk
      have hprob := prob_restrict_Ak_le_of_bound hT hX C0 G hC0pos hb hb1 hhpos hh_le_one
        hGge1r hCh hC0r m hm k hδle
      have hrew : 6 / h / (m : ℝ) = (48 * max C0 1 * G r) / (m : ℝ) := by
        rw [hsix]
      simpa only [Ak, hrew] using hprob
    have hAk_enn : ∀ k ≥ n0,
        P {ω | DLoc.restrict b (X ω) ∈ Ak k} ≤
          ENNReal.ofReal ((48 * max C0 1 * G r) / (m : ℝ)) := by
      intro k hk
      have hreal := hAk_prob_real k hk
      rw [← ofReal_measureReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hpreB_eq : {ω | DLoc.restrict b (X ω) ∈ B} =
        ⋃ k : ℕ, {ω | DLoc.restrict b (X ω) ∈ Ak k} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hB_union]
    have hmonoPre : Monotone (fun k : ℕ => {ω | DLoc.restrict b (X ω) ∈ Ak k}) := by
      intro a b hab ω hω
      exact hAk_mono hab hω
    have htend := tendsto_measure_iUnion_atTop (μ := P)
      (s := fun k : ℕ => {ω | DLoc.restrict b (X ω) ∈ Ak k}) hmonoPre
    rw [hpreB_eq]
    exact le_of_tendsto htend (Eventually.mono (eventually_ge_atTop n0) hAk_enn)
  · intro g hg
    have hnot : ¬ ∀ᶠ n in atTop, m < DPathGridCount b g n r := by
      simpa only [B, Set.mem_ofPred_eq] using hg
    have hfreq_not : ∃ᶠ n in atTop, ¬ m < DPathGridCount b g n r :=
      Filter.not_eventually.mp hnot
    have hfreq : ∃ᶠ n in atTop, DPathGridCount b g n r ≤ m :=
      hfreq_not.mono (fun n hn => le_of_not_gt hn)
    obtain ⟨τ, hτ_mono, hτ0, hτm, hdyad⟩ :=
      exists_grid_breaks_limit b hb hb1 g r hr.le m hm hfreq
    exact oscCover_of_grid_breaks b hb g r hr.le m hτ_mono hτ0 hτm hdyad

/-- Up to an event of probability at most `C ψ(1/r) / m`, the interval `[0, b)` is a union of `m`
intervals on which `X` oscillates by at most `2 r`. -/
theorem exists_measure_not_oscCover_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc} (hT : T.Admissible)
    (hX : IsLevyProcess T X P) :
    ∃ C r₀ : ℝ, 0 < C ∧ 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∀ b : ℝ≥0, 0 < b → b ≤ 1 →
      ∀ m : ℕ, 0 < m → ∃ B : Set (D (b : ℝ) ℝ), MeasurableSet B ∧
        P {ω | DLoc.restrict b (X ω) ∈ B} ≤ ENNReal.ofReal (C * T.psi r⁻¹ / m) ∧
        ∀ g ∉ B, OscCover g r m := by
  obtain ⟨C0, hC0pos, hC0⟩ := exists_measure_sup_le P
  have hC0T : ∀ {Y : Ω → DLoc}, IsLevyProcess T Y P → ∀ (t : ℝ≥0) {x : ℝ}, 0 < x →
      P {ω | ∃ u ≤ t, x < |DLoc.eval u (Y ω)|} ≤
        ENNReal.ofReal (C0 * (t : ℝ) * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹)) :=
    fun {Y} hY => hC0 hT hY
  obtain ⟨Lpsi, hLpsi1, hpsi_pos, _hpsi_mono⟩ := exists_psi_pos_strictMonoOn hT
  let M : ℝ := max C0 1
  have hMge1 : 1 ≤ M := le_max_right C0 1
  have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hMge1
  let c : ℝ := 1 / (8 * M)
  have hcpos : 0 < c := by positivity
  have hc_le_one : c ≤ 1 := by
    dsimp [c]
    rw [div_le_one (by positivity : (0 : ℝ) < 8 * M)]
    nlinarith [hMge1]
  have hC0c : C0 * c ≤ 1 / 8 := by
    have hC0M : C0 ≤ M := le_max_left C0 1
    dsimp [c]
    rw [mul_one_div, div_le_iff₀ (by positivity : (0 : ℝ) < 8 * M)]
    nlinarith [hMpos, hC0M]
  let ratioTarget : ℝ := max (2 * max T.d 0) 1
  have hratioTarget_ge1 : 1 ≤ ratioTarget := le_max_right _ _
  have hratioTarget_ge_drift : 2 * max T.d 0 ≤ ratioTarget := le_max_left _ _
  have hev_ratio := (tendsto_psi_div_atTop hT).eventually
    (eventually_ge_atTop ratioTarget)
  rw [Filter.eventually_atTop] at hev_ratio
  obtain ⟨Lratio, hLratio⟩ := hev_ratio
  let Lall : ℝ := max Lratio Lpsi
  have hLpsi_le_Lall : Lpsi ≤ Lall := le_max_right Lratio Lpsi
  have hLratio_le_Lall : Lratio ≤ Lall := le_max_left Lratio Lpsi
  have hLall_ge_one : 1 ≤ Lall := le_trans hLpsi1 hLpsi_le_Lall
  have hLall_pos : 0 < Lall := lt_of_lt_of_le zero_lt_one hLall_ge_one
  let r0 : ℝ := Lall⁻¹
  have hr0pos : 0 < r0 := inv_pos.mpr hLall_pos
  have hr0_le_one : r0 ≤ 1 := inv_le_one_of_one_le₀ hLall_ge_one
  refine ⟨48 * M, r0, by positivity, hr0pos, ?_⟩
  intro r hr hrle b hb hb1 m hm
  have hLall_le_inv : Lall ≤ r⁻¹ := by
    apply (le_inv_comm₀ hLall_pos hr).mpr
    simpa [r0] using hrle
  have hLpsi_le_inv : Lpsi ≤ r⁻¹ := le_trans hLpsi_le_Lall hLall_le_inv
  have hLratio_le_inv : Lratio ≤ r⁻¹ := le_trans hLratio_le_Lall hLall_le_inv
  have hratio_ge : ratioTarget ≤ T.psi r⁻¹ / r⁻¹ := hLratio (r⁻¹) hLratio_le_inv
  have hdiv_eq : T.psi r⁻¹ / r⁻¹ = r * T.psi r⁻¹ := by
    field_simp [ne_of_gt hr]
  have hratio_r : ratioTarget ≤ r * T.psi r⁻¹ := by
    simpa only [hdiv_eq] using hratio_ge
  have hpsi_pos' : 0 < T.psi r⁻¹ := hpsi_pos (r⁻¹) hLpsi_le_inv
  have hr_le_one : r ≤ 1 := hrle.trans hr0_le_one
  have hr_inv_ge1 : 1 ≤ r⁻¹ := (le_inv_comm₀ zero_lt_one hr).mpr (by simpa using hr_le_one)
  have hpsi_ge_inv : r⁻¹ ≤ T.psi r⁻¹ := by
    have h1 : 1 * r⁻¹ ≤ (r * T.psi r⁻¹) * r⁻¹ :=
      mul_le_mul_of_nonneg_right (le_trans hratioTarget_ge1 hratio_r) (inv_nonneg.mpr hr.le)
    have hsimp : (r * T.psi r⁻¹) * r⁻¹ = T.psi r⁻¹ := by
      field_simp [ne_of_gt hr]
    simpa only [one_mul, hsimp] using h1
  have hpsi_ge1 : 1 ≤ T.psi r⁻¹ := le_trans hr_inv_ge1 hpsi_ge_inv
  have hdrift : 2 * max T.d 0 * r⁻¹ ≤ T.psi r⁻¹ := by
    have h1 : ratioTarget * r⁻¹ ≤ (r * T.psi r⁻¹) * r⁻¹ :=
      mul_le_mul_of_nonneg_right hratio_r (inv_nonneg.mpr hr.le)
    have hsimp : (r * T.psi r⁻¹) * r⁻¹ = T.psi r⁻¹ := by
      field_simp [ne_of_gt hr]
    have h2 : (2 * max T.d 0) * r⁻¹ ≤ ratioTarget * r⁻¹ :=
      mul_le_mul_of_nonneg_right hratioTarget_ge_drift (inv_nonneg.mpr hr.le)
    exact h2.trans (by simpa only [hsimp] using h1)
  let H : ℝ := 2 * max T.d 0 * r⁻¹ + T.psi r⁻¹
  have hH0 : 0 ≤ H := by
    dsimp [H]
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (le_max_right T.d 0)) (inv_nonneg.mpr hr.le))
      hpsi_pos'.le
  let h : ℝ := c / T.psi r⁻¹
  have hhpos : 0 < h := div_pos hcpos hpsi_pos'
  have hh_le_one : h ≤ 1 := by
    have hle_c : h ≤ c := by
      dsimp [h]
      rw [div_le_iff₀ hpsi_pos']
      nlinarith [hcpos, hpsi_ge1]
    exact hle_c.trans hc_le_one
  have hpow2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hev_delta : ∀ᶠ n in atTop, (gridDelta b n : ℝ) ≤ h / 2 := by
    have hthreshold : 0 < 2 * (b : ℝ) / h := by positivity
    filter_upwards [hpow2.eventually (eventually_ge_atTop (2 * (b : ℝ) / h))] with n hn
    have hpowpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hcast : (gridDelta b n : ℝ) = (b : ℝ) / (2 : ℝ) ^ n := by
      simp only [gridDelta, gridN, NNReal.coe_div]
      push_cast
      norm_num
    rw [hcast, div_le_div_iff₀ hpowpos (by norm_num : (0 : ℝ) < 2)]
    have hmul := mul_le_mul_of_nonneg_left hn hhpos.le
    field_simp [ne_of_gt hhpos] at hmul
    nlinarith
  rw [Filter.eventually_atTop] at hev_delta
  obtain ⟨n0, hn0⟩ := hev_delta
  let Ak : ℕ → Set (D (b : ℝ) ℝ) := fun k =>
    {g | ∀ n, k ≤ n → m < DPathGridCount b g n r}
  let B : Set (D (b : ℝ) ℝ) := {g | ∀ᶠ n in atTop, m < DPathGridCount b g n r}
  have hB_union : B = ⋃ k : ℕ, Ak k := by
    ext g
    simp only [B, Ak, Set.mem_ofPred_eq, Set.mem_iUnion, Filter.eventually_atTop]
  have hAk_mono : Monotone Ak := by
    intro a b hab g hg n hbn
    exact hg n (le_trans hab hbn)
  have hAk_meas : ∀ k, MeasurableSet (Ak k) := by
    intro k
    have hsetAk : Ak k = ⋂ n : ℕ, {g : D (b : ℝ) ℝ | k ≤ n → m < DPathGridCount b g n r} := by
      ext g
      simp [Ak]
    rw [hsetAk]
    apply MeasurableSet.iInter
    intro n
    by_cases hkn : k ≤ n
    · have hsetn : {g : D (b : ℝ) ℝ | k ≤ n → m < DPathGridCount b g n r} =
          {g : D (b : ℝ) ℝ | m < DPathGridCount b g n r} := by
        ext g
        simp [hkn]
      rw [hsetn]
      exact measurableSet_DPathGridCount_gt b n m r
    · have hsetn : {g : D (b : ℝ) ℝ | k ≤ n → m < DPathGridCount b g n r} = Set.univ := by
        ext g
        simp [hkn]
      rw [hsetn]
      exact MeasurableSet.univ
  have hBmeas : MeasurableSet B := measurableSet_eventually_DPathGridCount_gt b m r
  refine ⟨B, hBmeas, ?_, ?_⟩
  · have hcdef : c = 1 / (8 * max C0 1) := by
      dsimp [c, M]
    have hhdef : h = c / T.psi r⁻¹ := rfl
    have hAk_prob_real : ∀ k ≥ n0,
        P.real {ω | DLoc.restrict b (X ω) ∈ Ak k} ≤
          (48 * M * T.psi r⁻¹) / (m : ℝ) := by
      intro k hk
      have hδle : (gridDelta b k : ℝ) ≤ h / 2 := hn0 k hk
      simpa only [Ak] using
        prob_restrict_Ak_le hT hX C0 hC0pos hC0T hb hb1 hr hhpos hh_le_one hcpos hcdef hhdef hC0c
          hpsi_ge1 hdrift m hm k hδle
    have hAk_enn : ∀ k ≥ n0,
        P {ω | DLoc.restrict b (X ω) ∈ Ak k} ≤
          ENNReal.ofReal ((48 * M * T.psi r⁻¹) / (m : ℝ)) := by
      intro k hk
      have hreal := hAk_prob_real k hk
      rw [← ofReal_measureReal (measure_ne_top P _)]
      exact ENNReal.ofReal_le_ofReal hreal
    have hpreB_eq : {ω | DLoc.restrict b (X ω) ∈ B} =
        ⋃ k : ℕ, {ω | DLoc.restrict b (X ω) ∈ Ak k} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hB_union]
    have hmonoPre : Monotone (fun k : ℕ => {ω | DLoc.restrict b (X ω) ∈ Ak k}) := by
      intro a b hab ω hω
      exact hAk_mono hab hω
    have htend := tendsto_measure_iUnion_atTop (μ := P)
      (s := fun k : ℕ => {ω | DLoc.restrict b (X ω) ∈ Ak k}) hmonoPre
    rw [hpreB_eq]
    exact le_of_tendsto htend (Eventually.mono (eventually_ge_atTop n0) hAk_enn)
  · intro g hg
    have hnot : ¬ ∀ᶠ n in atTop, m < DPathGridCount b g n r := by
      simpa only [B, Set.mem_ofPred_eq] using hg
    have hfreq_not : ∃ᶠ n in atTop, ¬ m < DPathGridCount b g n r :=
      Filter.not_eventually.mp hnot
    have hfreq : ∃ᶠ n in atTop, DPathGridCount b g n r ≤ m :=
      hfreq_not.mono (fun n hn => le_of_not_gt hn)
    obtain ⟨τ, hτ_mono, hτ0, hτm, hdyad⟩ :=
      exists_grid_breaks_limit b hb hb1 g r hr.le m hm hfreq
    exact oscCover_of_grid_breaks b hb g r hr.le m hτ_mono hτ0 hτm hdyad

end LevyMaps
