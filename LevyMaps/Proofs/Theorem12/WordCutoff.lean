module

public import LevyMaps.Proofs.Theorem12.CutoffCodes
public import LevyMaps.Proofs.Theorem12.WordPath
public import LevyMaps.Proofs.Levy.PermutedPath
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# The codes of a random word are close to those of its path with a cutoff
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval

/-- The law of a random row of `n` degrees with law `ν` and of an independent uniform permutation. -/
def arrangedLaw {n : ℕ} (ν : Measure (Fin n → ℕ)) : Measure ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
  ν.prod (uniformOn univ)

/-- The rescaled path of the arrangement `ω.2` of the degrees `ω.1`. -/
def arrangedPath {n : ℕ} (r : ℝ) (ω : (Fin n → ℕ) × Equiv.Perm (Fin n)) : D 1 ℝ :=
  wordPath n r (arrangedWord ω.1 ω.2)

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]

private lemma wordWalk_succ_local (k : ℕ → ℕ) (i : ℕ) :
    wordWalk k (i + 1) = wordWalk k i + ((k i : ℤ) - 1) := by
  rw [wordWalk, wordWalk, Finset.sum_range_succ]

private lemma sum_take_arrangedWord_eq_wordWalk {n : ℕ} (x : Fin n → ℕ)
    (p : Equiv.Perm (Fin n)) :
    ∀ j ≤ n, ((((List.ofFn fun i : Fin n => x (p i)).take j).map fun k : ℕ =>
        (k : ℤ) - 1)).sum = wordWalk (arrangedWord x p) j := by
  intro j
  induction j with
  | zero =>
      intro _
      simp [wordWalk]
  | succ j ih =>
      intro hj
      have hjlt : j < n := hj
      have hjle : j ≤ n := le_of_lt hjlt
      let L : List ℕ := List.ofFn fun i : Fin n => x (p i)
      let Lm : List ℤ := L.map fun k : ℕ => (k : ℤ) - 1
      have hL : (L.take (j + 1)).map (fun k : ℕ => (k : ℤ) - 1) = Lm.take (j + 1) := by
        simp [Lm, L, List.map_take]
      have hlen : j < Lm.length := by
        simp [Lm, L, hjlt]
      rw [hL, List.sum_take_succ Lm j hlen]
      have hget : Lm[j] = ((x (p ⟨j, hjlt⟩) : ℤ) - 1) := by
        simp [Lm, L, List.getElem_ofFn]
      rw [hget]
      have hprev : (Lm.take j).sum = wordWalk (arrangedWord x p) j := by
        simpa [Lm, L] using ih hjle
      rw [hprev, wordWalk_succ_local]
      simp [arrangedWord, hjlt]

private lemma pathHeight_wordPath_eq (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ)
    {s t : I} (hst : s ≤ t) :
    pathHeight (wordPath n r k) s t =
      (∑ i ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊,
        residualGap k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ i) / r := by
  set S : ℕ := ⌊(n : ℝ) * (s : ℝ)⌋₊
  set T : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have h0s : (0 : I) ≤ s := s.2.1
  have hinf0 : pathInf (wordPath n r k) 0 s = (wordInf k 0 S : ℝ) / r := by
    simpa [S] using pathInf_wordPath n hr k h0s
  have hinfst : pathInf (wordPath n r k) s t = (wordInf k S T : ℝ) / r := by
    simpa [S, T] using pathInf_wordPath n hr k hst
  have hmax : max (pathInf (wordPath n r k) 0 s) (pathInf (wordPath n r k) s t) =
      (max (wordInf k 0 S) (wordInf k S T) : ℝ) / r := by
    rw [hinf0, hinfst, ← max_div_div_right hr.le]
  have hfs : wordPath n r k s = (wordWalk k S : ℝ) / r := rfl
  have hft : wordPath n r k t = (wordWalk k T : ℝ) / r := rfl
  have hST : S ≤ T := by
    dsimp [S, T]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
  have hsum := sum_abs_wordResidual_sub k hST
  have hsumR : ((∑ i ∈ Finset.range T,
      |(wordResidual k i S : ℤ) - (wordResidual k i T : ℤ)| : ℤ) : ℝ) =
      ((wordWalk k S - max (wordInf k 0 S) (wordInf k S T) +
        (wordWalk k T - wordInf k S T) : ℤ) : ℝ) := by
    exact_mod_cast hsum
  have hgap_sum : (∑ i ∈ Finset.range T, residualGap k S T i) =
      ((∑ i ∈ Finset.range T,
        |(wordResidual k i S : ℤ) - (wordResidual k i T : ℤ)| : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [residualGap, Int.cast_abs]
  have hrhs : (∑ i ∈ Finset.range T, residualGap k S T i) / r =
      (wordPath n r k s - max (pathInf (wordPath n r k) 0 s)
        (pathInf (wordPath n r k) s t) +
        (wordPath n r k t - pathInf (wordPath n r k) s t)) := by
    rw [hgap_sum, hsumR, hmax, hfs, hft, hinfst]
    push_cast
    field_simp [hr.ne']
  simpa [pathHeight, S, T] using hrhs.symm

private lemma eps_lt_step_iff_floor_lt {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (k : ℕ) :
    ε < ((k : ℝ) - 1) / r ↔ ⌊ε * r + 1⌋₊ < k := by
  have hnonneg : (0 : ℝ) ≤ ε * r + 1 := by positivity
  rw [Nat.floor_lt hnonneg]
  rw [lt_div_iff₀ hr]
  constructor <;> intro h <;> linarith

private lemma abs_varianceLarge_le {k : ℕ} {h : ℝ} (hk : 2 ≤ k) (h0 : 0 ≤ h)
    (hle : h ≤ (k : ℝ) - 1) :
    |h * ((k : ℝ) - h) / ((k : ℝ) + 1) - (h - h ^ 2 / ((k : ℝ) - 1))| ≤ 3 := by
  have hkR : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (show 1 < k by omega)
  have hk1pos : 0 < (k : ℝ) - 1 := by linarith
  have hkp1pos : 0 < (k : ℝ) + 1 := by linarith
  have hdenpos : 0 < ((k : ℝ) + 1) * ((k : ℝ) - 1) := mul_pos hkp1pos hk1pos
  have heq : h * ((k : ℝ) - h) / ((k : ℝ) + 1) -
        (h - h ^ 2 / ((k : ℝ) - 1)) =
      h * (2 * h - ((k : ℝ) - 1)) / (((k : ℝ) + 1) * ((k : ℝ) - 1)) := by
    field_simp [hkp1pos.ne', hk1pos.ne']
    ring
  rw [heq, abs_div, abs_of_pos hdenpos]
  have hnum : |h * (2 * h - ((k : ℝ) - 1))| ≤
      ((k : ℝ) + 1) * ((k : ℝ) - 1) := by
    have h2 : |2 * h - ((k : ℝ) - 1)| ≤ (k : ℝ) - 1 := by
      rw [abs_le]
      constructor <;> linarith
    have hprod : |h * (2 * h - ((k : ℝ) - 1))| =
        h * |2 * h - ((k : ℝ) - 1)| := by
      rw [abs_mul, abs_of_nonneg h0]
    rw [hprod]
    have hh : h * |2 * h - ((k : ℝ) - 1)| ≤ ((k : ℝ) - 1) * ((k : ℝ) - 1) :=
      mul_le_mul hle h2 (abs_nonneg _) (by linarith)
    have hsq : ((k : ℝ) - 1) * ((k : ℝ) - 1) ≤
        ((k : ℝ) + 1) * ((k : ℝ) - 1) := by
      nlinarith
    exact le_trans hh hsq
  have hdiv : |h * (2 * h - ((k : ℝ) - 1))| /
        (((k : ℝ) + 1) * ((k : ℝ) - 1)) ≤ 1 := by
    rw [div_le_iff₀ hdenpos]
    simpa using hnum
  exact le_trans hdiv (by norm_num)

private lemma abs_distanceLarge_le (k : ℕ) (h : ℝ) :
    |min h ((k : ℝ) - h) - min h ((k : ℝ) - 1 - h)| ≤ 1 := by
  have hb := abs_min_sub_min_le_max h ((k : ℝ) - h) h ((k : ℝ) - 1 - h)
  have hdiff : ((k : ℝ) - h) - ((k : ℝ) - 1 - h) = 1 := by ring
  rw [hdiff, sub_self, abs_zero] at hb
  simpa using hb

private lemma residualGap_le_cast_sub_one (k : ℕ → ℕ) (s t i : ℕ) (hk : 2 ≤ k i) :
    residualGap k s t i ≤ (k i : ℝ) - 1 := by
  have h1 := wordResidual_le k i s
  have h2 := wordResidual_le k i t
  have hcast : ((k i - 1 : ℕ) : ℝ) = (k i : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have h1r : (wordResidual k i s : ℝ) ≤ (k i : ℝ) - 1 := by
    have h1c : (wordResidual k i s : ℝ) ≤ ((k i - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [hcast] at h1c
  have h2r : (wordResidual k i t : ℝ) ≤ (k i : ℝ) - 1 := by
    have h2c : (wordResidual k i t : ℝ) ≤ ((k i - 1 : ℕ) : ℝ) := by exact_mod_cast h2
    rwa [hcast] at h2c
  have h1n : 0 ≤ (wordResidual k i s : ℝ) := Nat.cast_nonneg _
  have h2n : 0 ≤ (wordResidual k i t : ℝ) := Nat.cast_nonneg _
  unfold residualGap
  rw [abs_le]
  constructor <;> linarith

/-- The number of large degrees is controlled by the sum of the squares of the rescaled steps. -/
theorem card_large_mul_sq_le_energy {n : ℕ} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) {T : ℕ} (hT : T ≤ n) :
    ((((Finset.range T).filter fun i => ⌊ε * r + 1⌋₊ < arrangedWord x p i).card : ℝ) *
        ε ^ 2) ≤
      ∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2 := by
  classical
  let B : ℕ := ⌊ε * r + 1⌋₊
  let F : Finset ℕ := (Finset.range T).filter fun i => B < arrangedWord x p i
  let g : ℕ → ℝ := fun i => (((arrangedWord x p i : ℝ) - 1) / r) ^ 2
  have hB1 : 1 ≤ B := by
    dsimp [B]
    rw [Nat.one_le_floor_iff]
    have : 0 < ε * r := mul_pos hε hr
    linarith
  have hterm : ∀ i ∈ F, ε ^ 2 ≤ g i := by
    intro i hi
    have hiT : i < T := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hiB : B < arrangedWord x p i := (Finset.mem_filter.mp hi).2
    have hlt_real : ε * r + 1 < (arrangedWord x p i : ℝ) := by
      have := (Nat.floor_lt (by positivity : (0 : ℝ) ≤ ε * r + 1)).mp hiB
      simpa [B] using this
    have hstep : ε < ((arrangedWord x p i : ℝ) - 1) / r := by
      rw [lt_div_iff₀ hr]
      linarith
    have hstep0 : 0 ≤ ((arrangedWord x p i : ℝ) - 1) / r := by
      have : 0 < ((arrangedWord x p i : ℝ) - 1) / r := lt_trans hε hstep
      exact this.le
    have hsq := pow_le_pow_left₀ hε.le hstep.le 2
    simpa [g] using hsq
  calc
    ((F.card : ℝ) * ε ^ 2) = ∑ i ∈ F, ε ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ F, g i := Finset.sum_le_sum hterm
    _ ≤ ∑ i ∈ Finset.range n, g i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) hT)
      · intro i _ _
        exact sq_nonneg _
    _ = ∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2 := by
      have htofin : (∑ i ∈ Finset.range n, g i) =
          ∑ i : Fin n, (((x (p i) : ℝ) - 1) / r) ^ 2 := by
        rw [(Fin.sum_univ_eq_sum_range g n).symm]
        apply Finset.sum_congr rfl
        intro i _
        simp [g, arrangedWord, i.isLt]
      rw [htofin]
      exact Equiv.sum_comp p (fun i : Fin n => (((x i : ℝ) - 1) / r) ^ 2)

/-- The path of an arrangement is the permuted path of its rescaled steps. -/
theorem arrangedPath_eq_permutedPath {n : ℕ} (r : ℝ) (ω : (Fin n → ℕ) × Equiv.Perm (Fin n)) :
    arrangedPath r ω =
      permutedPath (fun i : Fin n => ((ω.1 i : ℝ) - 1) / r) ω.2 := by
  ext u
  let m : ℕ := ⌊(n : ℝ) * (u : ℝ)⌋₊
  let k : ℕ → ℕ := arrangedWord ω.1 ω.2
  let y : Fin n → ℝ := fun i => ((ω.1 i : ℝ) - 1) / r
  have hm : m ≤ n := by
    have hu : (u : ℝ) ≤ 1 := u.2.2
    have hmul : (n : ℝ) * (u : ℝ) ≤ (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)
    have hfloor : ⌊(n : ℝ) * (u : ℝ)⌋₊ ≤ ⌊(n : ℝ)⌋₊ := Nat.floor_mono hmul
    simpa [m] using hfloor
  have hword : (wordWalk k m : ℝ) / r =
      ∑ i : Fin n, if (i : ℕ) < m then y (ω.2 i) else 0 := by
    rw [wordWalk, Int.cast_sum, Finset.sum_div]
    have hlhs : (∑ j ∈ Finset.range m, (((k j : ℤ) - 1 : ℤ) : ℝ) / r) =
        ∑ j ∈ Finset.range n, if j < m then (((k j : ℤ) - 1 : ℤ) : ℝ) / r else 0 := by
      rw [show (∑ j ∈ Finset.range m, (((k j : ℤ) - 1 : ℤ) : ℝ) / r) =
          ∑ j ∈ Finset.range m,
            (if j < m then (((k j : ℤ) - 1 : ℤ) : ℝ) / r else 0) by
        apply Finset.sum_congr rfl
        intro j hj
        have hjm : j < m := Finset.mem_range.mp hj
        simp [hjm]]
      rw [← Finset.sum_range_add_sum_Ico
        (fun j => if j < m then (((k j : ℤ) - 1 : ℤ) : ℝ) / r else 0) hm]
      have hzero : (∑ j ∈ Finset.Ico m n,
          if j < m then (((k j : ℤ) - 1 : ℤ) : ℝ) / r else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjm : ¬ j < m := by
          have := (Finset.mem_Ico.mp hj).1
          omega
        simp [hjm]
      rw [hzero, add_zero]
    let f : ℕ → ℝ := fun j =>
      if hj : j < n then (if j < m then y (ω.2 ⟨j, hj⟩) else 0) else 0
    have hfin : (∑ i : Fin n, if (i : ℕ) < m then y (ω.2 i) else 0) =
        ∑ i : Fin n, f i := by
      apply Finset.sum_congr rfl
      intro i _
      simp [f, i.isLt]
    rw [hlhs, hfin, Fin.sum_univ_eq_sum_range f n]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    by_cases hjm : j < m
    · have hk : k j = ω.1 (ω.2 ⟨j, hjn⟩) := by
        simp [k, arrangedWord, hjn]
      simp only [hjm, ↓reduceIte, f, hjn, ↓reduceDIte]
      change (((k j : ℤ) - 1 : ℤ) : ℝ) / r = y (ω.2 ⟨j, hjn⟩)
      rw [hk]
      simp [y]
    · simp [hjm, f, hjn]
  change (wordWalk k m : ℝ) / r = permutedPath y ω.2 u
  rw [hword]
  dsimp [permutedPath]
  rw [Finset.sum_filter]

private lemma exists_time_wordPath_eq {n : ℕ} (hn : 0 < n) (r : ℝ) (k : ℕ → ℕ)
    {j : ℕ} (hj : j ≤ n) :
    ∃ u : I, wordPath n r k u = (wordWalk k j : ℝ) / r := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let u : I := ⟨(j : ℝ) / (n : ℝ),
    div_nonneg (Nat.cast_nonneg j) hnR.le,
    (div_le_one hnR).2 (by exact_mod_cast hj)⟩
  refine ⟨u, ?_⟩
  have hfloor : ⌊(n : ℝ) * (u : ℝ)⌋₊ = j := by
    have : (n : ℝ) * (u : ℝ) = (j : ℝ) := by
      dsimp [u]
      field_simp [hnR.ne']
    rw [this, Nat.floor_natCast]
  simp [wordPath, hfloor]


/-- The variance code of a word and the code of its path with a cutoff differ by the error of the small degrees
and a constant for each large degree. -/
theorem abs_wordLabelVar_sub_cutoffCode_le (n : ℕ) {r : ℝ} (hr : 0 < r)
    (k : ℕ → ℕ) {s t : I} (hst : s ≤ t) {ε : ℝ} (hε : 0 < ε)
    (hT : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n) :
    |wordLabelVar k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ / r -
        cutoffCode varCost (1 / 3) ε (wordPath n r k) s t| ≤
      (|smallVarianceError ⌊ε * r + 1⌋₊ k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊| +
        3 * (((Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊).filter fun i =>
          ⌊ε * r + 1⌋₊ < k i).card : ℝ)) / r := by
  classical
  set S : ℕ := ⌊(n : ℝ) * (s : ℝ)⌋₊
  set T : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  set B : ℕ := ⌊ε * r + 1⌋₊
  have hST : S ≤ T := by
    dsimp [S, T]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
  have hB1 : 1 ≤ B := by
    dsimp [B]
    rw [Nat.one_le_floor_iff]
    have : 0 < ε * r := mul_pos hε hr
    linarith
  let hfun : ℕ → ℝ := fun i => residualGap k S T i
  let wfun : ℕ → ℝ := fun i => hfun i * ((k i : ℝ) - hfun i) / ((k i : ℝ) + 1)
  let vfun : ℕ → ℝ := fun i => varCost (hfun i / r) (((k i : ℝ) - 1) / r)
  have hres_div : ∀ i, |(wordResidual k i S : ℝ) / r - (wordResidual k i T : ℝ) / r| =
      hfun i / r := by
    intro i
    rw [← sub_div, abs_div, abs_of_pos hr]
    rfl
  have hpath := pathHeight_wordPath_eq n hr k hst
  have htsum := tsum_largeJumps_wordPath n hr k hε
    (fun q : ℝ × ℝ × ℝ => varCost |q.1 - q.2.1| q.2.2 -
      (1 / 3 : ℝ) * |q.1 - q.2.1|) s t
  have hcut : cutoffCode varCost (1 / 3) ε (wordPath n r k) s t =
      (∑ i ∈ Finset.range n,
        if B < k i then vfun i - (1 / 3) * (hfun i / r) else 0) +
        (1 / 3) * ((∑ i ∈ Finset.range T, hfun i) / r) := by
    rw [cutoffCode, htsum, hpath]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hcond : ε < ((k i : ℝ) - 1) / r ↔ B < k i :=
        eps_lt_step_iff_floor_lt hr hε (k i)
      by_cases hc : B < k i
      · have hc' : ε < ((k i : ℝ) - 1) / r := hcond.mpr hc
        simp only [hc', ↓reduceIte, hc]
        rw [hres_div i]
      · have hc' : ¬ ε < ((k i : ℝ) - 1) / r := fun h => hc (hcond.mp h)
        simp [hc, hc']
  have hIco_zero : ∀ i ∈ Finset.Ico T n,
      (if B < k i then vfun i - (1 / 3) * (hfun i / r) else 0) = 0 := by
    intro i hi
    have hTi : T ≤ i := (Finset.mem_Ico.mp hi).1
    have hSi : S ≤ i := le_trans hST hTi
    have hgap : hfun i = 0 := by
      dsimp [hfun, residualGap]
      have hS0 : wordResidual k i S = 0 := by
        unfold wordResidual
        rw [ite_eq_right (not_lt.mpr hSi)]
      have hT0 : wordResidual k i T = 0 := by
        unfold wordResidual
        rw [ite_eq_right (not_lt.mpr hTi)]
      simp [hS0, hT0]
    simp [hgap, vfun, varCost]
  have hsum_n : (∑ i ∈ Finset.range n,
        if B < k i then vfun i - (1 / 3) * (hfun i / r) else 0) =
      ∑ i ∈ Finset.range T,
        if B < k i then vfun i - (1 / 3) * (hfun i / r) else 0 := by
    rw [← Finset.sum_range_add_sum_Ico
      (fun i => if B < k i then vfun i - (1 / 3) * (hfun i / r) else 0) hT]
    have hzero : (∑ i ∈ Finset.Ico T n,
        if B < k i then vfun i - (1 / 3) * (hfun i / r) else 0) = 0 :=
      Finset.sum_eq_zero hIco_zero
    rw [hzero, add_zero]
  have hph : (1 / 3) * ((∑ i ∈ Finset.range T, hfun i) / r) =
      ∑ i ∈ Finset.range T, hfun i / (3 * r) := by
    rw [← Finset.sum_div]
    field_simp [hr.ne']
  let cfun : ℕ → ℝ := fun i => if B < k i then vfun i else hfun i / (3 * r)
  have hcut' : cutoffCode varCost (1 / 3) ε (wordPath n r k) s t =
      ∑ i ∈ Finset.range T, cfun i := by
    rw [hcut, hsum_n, hph, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hc : B < k i
    · simp [cfun, hc]
      ring
    · simp [cfun, hc]
  have hword : wordLabelVar k S T / r = (∑ i ∈ Finset.range T, wfun i) / r := by
    unfold wordLabelVar
    rfl
  let large : Finset ℕ := (Finset.range T).filter fun i => B < k i
  let small : Finset ℕ := (Finset.range T).filter fun i => k i ≤ B
  have hsmall_not : small = (Finset.range T).filter fun i => ¬ B < k i := by
    ext i
    simp [small]
  have hdiff : wordLabelVar k S T / r -
        cutoffCode varCost (1 / 3) ε (wordPath n r k) s t =
      (∑ i ∈ large, (wfun i - r * vfun i) +
        ∑ i ∈ small, (wfun i - hfun i / 3)) / r := by
    have hsum_c : (∑ i ∈ Finset.range T, wfun i) / r -
        (∑ i ∈ Finset.range T, cfun i) =
        (∑ i ∈ Finset.range T, (wfun i - r * cfun i)) / r := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div]
      congr 1
      field_simp [hr.ne']
    have hsplit : (∑ i ∈ Finset.range T, (wfun i - r * cfun i)) =
        ∑ i ∈ large, (wfun i - r * vfun i) +
          ∑ i ∈ small, (wfun i - hfun i / 3) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range T)
        (fun i => B < k i) (fun i => wfun i - r * cfun i)]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hbi : B < k i := (Finset.mem_filter.mp hi).2
        simp [cfun, hbi]
      · rw [hsmall_not]
        apply Finset.sum_congr rfl
        intro i hi
        have hbi : ¬ B < k i := (Finset.mem_filter.mp hi).2
        have hki : k i ≤ B := le_of_not_gt hbi
        simp [cfun, hbi]
        field_simp [hr.ne']
    rw [hword, hcut', hsum_c, hsplit]
  have hlarge_bound : |∑ i ∈ large, (wfun i - r * vfun i)| ≤
      3 * (large.card : ℝ) := by
    have hterm : ∀ i ∈ large, |wfun i - r * vfun i| ≤ 3 := by
      intro i hi
      have hbi : B < k i := (Finset.mem_filter.mp hi).2
      have hki : 2 ≤ k i := by omega
      have hle : hfun i ≤ (k i : ℝ) - 1 := residualGap_le_cast_sub_one k S T i hki
      have hvar : r * vfun i = hfun i - hfun i ^ 2 / ((k i : ℝ) - 1) := by
        dsimp [vfun, varCost]
        have hk1 : ((k i : ℝ) - 1) ≠ 0 := by
          have : (1 : ℝ) < (k i : ℝ) := by exact_mod_cast (show 1 < k i by omega)
          linarith
        field_simp [hr.ne', hk1]
      rw [hvar]
      exact abs_varianceLarge_le hki (abs_nonneg _) hle
    calc
      |∑ i ∈ large, (wfun i - r * vfun i)|
          ≤ ∑ i ∈ large, |wfun i - r * vfun i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ large, (3 : ℝ) := Finset.sum_le_sum hterm
      _ = 3 * (large.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have hsmall_eq : (∑ i ∈ small, (wfun i - hfun i / 3)) =
      smallVarianceError B k S T := by
    unfold smallVarianceError
    apply Finset.sum_congr rfl
    intro i _
    dsimp [wfun, hfun, residualGap]
  rw [hdiff]
  simp only [abs_div, abs_of_pos hr]
  have hnum : |(∑ i ∈ large, (wfun i - r * vfun i)) +
        (∑ i ∈ small, (wfun i - hfun i / 3))| ≤
      |smallVarianceError B k S T| + 3 * (large.card : ℝ) := by
    have h1 : |(∑ i ∈ large, (wfun i - r * vfun i)) +
          (∑ i ∈ small, (wfun i - hfun i / 3))| ≤
        |∑ i ∈ large, (wfun i - r * vfun i)| +
          |∑ i ∈ small, (wfun i - hfun i / 3)| := abs_add_le _ _
    have h2 : |∑ i ∈ small, (wfun i - hfun i / 3)| =
        |smallVarianceError B k S T| := by rw [hsmall_eq]
    linarith
  exact div_le_div_of_nonneg_right hnum hr.le

/-- The distance code of a word and the code of its path with a cutoff differ by the error of the small degrees
and a constant for each large degree. -/
theorem abs_wordLoopDist_sub_cutoffCode_le (n : ℕ) {r : ℝ} (hr : 0 < r)
    (k : ℕ → ℕ) {s t : I} (hst : s ≤ t) {ε : ℝ} (hε : 0 < ε)
    (hT : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n) :
    |wordLoopDist k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ / r -
        cutoffCode distCost (1 / 2) ε (wordPath n r k) s t| ≤
      (|smallDistanceError ⌊ε * r + 1⌋₊ k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊| +
        (((Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊).filter fun i =>
          ⌊ε * r + 1⌋₊ < k i).card : ℝ)) / r := by
  classical
  set S : ℕ := ⌊(n : ℝ) * (s : ℝ)⌋₊
  set T : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  set B : ℕ := ⌊ε * r + 1⌋₊
  have hST : S ≤ T := by
    dsimp [S, T]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
  have hB1 : 1 ≤ B := by
    dsimp [B]
    rw [Nat.one_le_floor_iff]
    have : 0 < ε * r := mul_pos hε hr
    linarith
  let hfun : ℕ → ℝ := fun i => residualGap k S T i
  let wfun : ℕ → ℝ := fun i => min (hfun i) ((k i : ℝ) - hfun i)
  let vfun : ℕ → ℝ := fun i => distCost (hfun i / r) (((k i : ℝ) - 1) / r)
  have hres_div : ∀ i, |(wordResidual k i S : ℝ) / r - (wordResidual k i T : ℝ) / r| =
      hfun i / r := by
    intro i
    rw [← sub_div, abs_div, abs_of_pos hr]
    rfl
  have hpath := pathHeight_wordPath_eq n hr k hst
  have htsum := tsum_largeJumps_wordPath n hr k hε
    (fun q : ℝ × ℝ × ℝ => distCost |q.1 - q.2.1| q.2.2 -
      (1 / 2 : ℝ) * |q.1 - q.2.1|) s t
  have hcut : cutoffCode distCost (1 / 2) ε (wordPath n r k) s t =
      (∑ i ∈ Finset.range n,
        if B < k i then vfun i - (1 / 2) * (hfun i / r) else 0) +
        (1 / 2) * ((∑ i ∈ Finset.range T, hfun i) / r) := by
    rw [cutoffCode, htsum, hpath]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hcond : ε < ((k i : ℝ) - 1) / r ↔ B < k i :=
        eps_lt_step_iff_floor_lt hr hε (k i)
      by_cases hc : B < k i
      · have hc' : ε < ((k i : ℝ) - 1) / r := hcond.mpr hc
        simp only [hc', ↓reduceIte, hc]
        rw [hres_div i]
      · have hc' : ¬ ε < ((k i : ℝ) - 1) / r := fun h => hc (hcond.mp h)
        simp [hc, hc']
  have hIco_zero : ∀ i ∈ Finset.Ico T n,
      (if B < k i then vfun i - (1 / 2) * (hfun i / r) else 0) = 0 := by
    intro i hi
    have hTi : T ≤ i := (Finset.mem_Ico.mp hi).1
    have hSi : S ≤ i := le_trans hST hTi
    have hgap : hfun i = 0 := by
      dsimp [hfun, residualGap]
      have hS0 : wordResidual k i S = 0 := by
        unfold wordResidual
        rw [ite_eq_right (not_lt.mpr hSi)]
      have hT0 : wordResidual k i T = 0 := by
        unfold wordResidual
        rw [ite_eq_right (not_lt.mpr hTi)]
      simp [hS0, hT0]
    have hcutzero : (if B < k i then vfun i - (1 / 2) * (hfun i / r) else 0) = 0 := by
      by_cases hc : B < k i
      · have hk2 : 2 ≤ k i := by omega
        have hk1 : (1 : ℝ) < (k i : ℝ) := by exact_mod_cast (show 1 < k i by omega)
        have hnonneg : 0 ≤ ((k i : ℝ) - 1) / r := div_nonneg (by linarith) hr.le
        simp [hc, vfun, distCost, hgap, hnonneg]
      · simp [hc]
    exact hcutzero
  have hsum_n : (∑ i ∈ Finset.range n,
        if B < k i then vfun i - (1 / 2) * (hfun i / r) else 0) =
      ∑ i ∈ Finset.range T,
        if B < k i then vfun i - (1 / 2) * (hfun i / r) else 0 := by
    rw [← Finset.sum_range_add_sum_Ico
      (fun i => if B < k i then vfun i - (1 / 2) * (hfun i / r) else 0) hT]
    have hzero : (∑ i ∈ Finset.Ico T n,
        if B < k i then vfun i - (1 / 2) * (hfun i / r) else 0) = 0 :=
      Finset.sum_eq_zero hIco_zero
    rw [hzero, add_zero]
  have hph : (1 / 2) * ((∑ i ∈ Finset.range T, hfun i) / r) =
      ∑ i ∈ Finset.range T, hfun i / (2 * r) := by
    rw [← Finset.sum_div]
    field_simp [hr.ne']
  let cfun : ℕ → ℝ := fun i => if B < k i then vfun i else hfun i / (2 * r)
  have hcut' : cutoffCode distCost (1 / 2) ε (wordPath n r k) s t =
      ∑ i ∈ Finset.range T, cfun i := by
    rw [hcut, hsum_n, hph, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hc : B < k i
    · simp [cfun, hc]
      ring
    · simp [cfun, hc]
  have hword : wordLoopDist k S T / r = (∑ i ∈ Finset.range T, wfun i) / r := by
    unfold wordLoopDist
    rfl
  let large : Finset ℕ := (Finset.range T).filter fun i => B < k i
  let small : Finset ℕ := (Finset.range T).filter fun i => k i ≤ B
  have hsmall_not : small = (Finset.range T).filter fun i => ¬ B < k i := by
    ext i
    simp [small]
  have hdiff : wordLoopDist k S T / r -
        cutoffCode distCost (1 / 2) ε (wordPath n r k) s t =
      (∑ i ∈ large, (wfun i - r * vfun i) +
        ∑ i ∈ small, (wfun i - hfun i / 2)) / r := by
    have hsum_c : (∑ i ∈ Finset.range T, wfun i) / r -
        (∑ i ∈ Finset.range T, cfun i) =
        (∑ i ∈ Finset.range T, (wfun i - r * cfun i)) / r := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div]
      congr 1
      field_simp [hr.ne']
    have hsplit : (∑ i ∈ Finset.range T, (wfun i - r * cfun i)) =
        ∑ i ∈ large, (wfun i - r * vfun i) +
          ∑ i ∈ small, (wfun i - hfun i / 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range T)
        (fun i => B < k i) (fun i => wfun i - r * cfun i)]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hbi : B < k i := (Finset.mem_filter.mp hi).2
        simp [cfun, hbi]
      · rw [hsmall_not]
        apply Finset.sum_congr rfl
        intro i hi
        have hbi : ¬ B < k i := (Finset.mem_filter.mp hi).2
        have hki : k i ≤ B := le_of_not_gt hbi
        simp [cfun, hbi]
        field_simp [hr.ne']
    rw [hword, hcut', hsum_c, hsplit]
  have hlarge_bound : |∑ i ∈ large, (wfun i - r * vfun i)| ≤
      (large.card : ℝ) := by
    have hterm : ∀ i ∈ large, |wfun i - r * vfun i| ≤ 1 := by
      intro i hi
      have hbi : B < k i := (Finset.mem_filter.mp hi).2
      have hki : 2 ≤ k i := by omega
      have hvar : r * vfun i = min (hfun i) ((k i : ℝ) - 1 - hfun i) := by
        dsimp [vfun, distCost]
        have h1 : ((k i : ℝ) - 1) / r - hfun i / r =
            (((k i : ℝ) - 1) - hfun i) / r := by ring
        rw [h1, min_div_div_right hr.le, mul_div_cancel₀ _ hr.ne']
      rw [hvar]
      dsimp [wfun]
      have := abs_distanceLarge_le (k i) (hfun i)
      simpa [sub_sub] using this
    calc
      |∑ i ∈ large, (wfun i - r * vfun i)|
          ≤ ∑ i ∈ large, |wfun i - r * vfun i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ large, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (large.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have hsmall_eq : (∑ i ∈ small, (wfun i - hfun i / 2)) =
      smallDistanceError B k S T := by
    unfold smallDistanceError
    apply Finset.sum_congr rfl
    intro i _
    dsimp [wfun, hfun, residualGap]
  rw [hdiff]
  simp only [abs_div, abs_of_pos hr]
  have hnum : |(∑ i ∈ large, (wfun i - r * vfun i)) +
        (∑ i ∈ small, (wfun i - hfun i / 2))| ≤
      |smallDistanceError B k S T| + (large.card : ℝ) := by
    have h1 : |(∑ i ∈ large, (wfun i - r * vfun i)) +
          (∑ i ∈ small, (wfun i - hfun i / 2))| ≤
        |∑ i ∈ large, (wfun i - r * vfun i)| +
          |∑ i ∈ small, (wfun i - hfun i / 2)| := abs_add_le _ _
    have h2 : |∑ i ∈ small, (wfun i - hfun i / 2)| =
        |smallDistanceError B k S T| := by rw [hsmall_eq]
    linarith
  exact div_le_div_of_nonneg_right hnum hr.le

private lemma arrangedLaw_apply_lintegral {n : ℕ} (ν : Measure (Fin n → ℕ))
    (S : Set ((Fin n → ℕ) × Equiv.Perm (Fin n))) :
    arrangedLaw ν S = ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n)))
      (Prod.mk x ⁻¹' S) ∂ν := by
  rw [arrangedLaw, Measure.prod_apply (MeasurableSet.of_discrete)]

private lemma arrangedLaw_le_ofReal_add_two_mul {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν]
    (S T : Set ((Fin n → ℕ) × Equiv.Perm (Fin n))) (c : ℝ)
    (h : ∀ᵐ x ∂ν,
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' S) ≤
        ENNReal.ofReal c + 2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
          (Prod.mk x ⁻¹' T)) :
    arrangedLaw ν S ≤ ENNReal.ofReal c + 2 * arrangedLaw ν T := by
  classical
  rw [arrangedLaw_apply_lintegral ν S, arrangedLaw_apply_lintegral ν T]
  have hTmeas : Measurable (fun x : Fin n → ℕ =>
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' T)) :=
    measurable_measure_prodMk_left (MeasurableSet.of_discrete)
  have hcmeas : Measurable (fun _ : Fin n → ℕ => ENNReal.ofReal c) := measurable_const
  calc
    ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' S) ∂ν
        ≤ ∫⁻ x, (ENNReal.ofReal c + 2 *
            uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' T)) ∂ν :=
          lintegral_mono_ae h
    _ = (∫⁻ x, ENNReal.ofReal c ∂ν) +
          ∫⁻ x, 2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
            (Prod.mk x ⁻¹' T) ∂ν := by
          rw [lintegral_add_left hcmeas]
    _ = ENNReal.ofReal c +
          2 * ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n)))
            (Prod.mk x ⁻¹' T) ∂ν := by
          rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hTmeas]

private lemma sum_rescaled_eq {n : ℕ} {r : ℝ} (x : Fin n → ℕ)
    (hx : ∑ i, x i + 1 = n) :
    ∑ i : Fin n, (((x i : ℝ) - 1) / r) = -1 / r := by
  have hxR : (∑ i : Fin n, (x i : ℝ)) + 1 = (n : ℝ) := by
    exact_mod_cast hx
  have hsum : (∑ i : Fin n, ((x i : ℝ) - 1)) = -1 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    linarith
  rw [← Finset.sum_div, hsum]

private lemma arrangedLaw_energy_gt_le_sup {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν] {c r A : ℝ}
    (henergy : ∀ {m : ℕ} (y : Fin m → ℝ),
      ENNReal.ofReal c ≤ uniformOn (univ : Set (Equiv.Perm (Fin m)))
        {p | ∃ t : I, √((∑ i, y i ^ 2) / 8) ≤
          |permutedPath y p t - (∑ i, y i) / 2|})
    (hr : 0 < r) (hA : 0 < A) (hmean : 1 / (2 * r) ≤ A)
    (hsum : ∀ᵐ x ∂ν, ∑ i, x i + 1 = n) :
    ENNReal.ofReal c *
      arrangedLaw ν {ω | 32 * A ^ 2 <
        ∑ i : Fin n, (((ω.1 i : ℝ) - 1) / r) ^ 2} ≤
      arrangedLaw ν {ω | ∃ u : I, A < |arrangedPath r ω u|} := by
  classical
  let Aset : Set (Fin n → ℕ) :=
    {x | 32 * A ^ 2 < ∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2}
  let E : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | 32 * A ^ 2 < ∑ i : Fin n, (((ω.1 i : ℝ) - 1) / r) ^ 2}
  let Sup : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | ∃ u : I, A < |arrangedPath r ω u|}
  have hE : E = Aset ×ˢ (Set.univ : Set (Equiv.Perm (Fin n))) := by
    ext ω
    simp [E, Aset]
  have hLAE : arrangedLaw ν E = ν Aset := by
    rw [hE, arrangedLaw, Measure.prod_prod]
    simp
  change ENNReal.ofReal c * arrangedLaw ν E ≤ arrangedLaw ν Sup
  rw [hLAE, arrangedLaw_apply_lintegral ν Sup]
  have hpoint : ∀ᵐ x ∂ν,
      ENNReal.ofReal c * (Aset.indicator (1 : (Fin n → ℕ) → ENNReal)) x ≤
        uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' Sup) := by
    filter_upwards [hsum] with x hx
    by_cases hxA : x ∈ Aset
    · have hind : (Aset.indicator (1 : (Fin n → ℕ) → ENNReal)) x = 1 := by simp [hxA]
      rw [hind, mul_one]
      let y : Fin n → ℝ := fun i => ((x i : ℝ) - 1) / r
      have hq : 32 * A ^ 2 < ∑ i : Fin n, y i ^ 2 := hxA
      have hysum : ∑ i : Fin n, y i = -1 / r := sum_rescaled_eq x hx
      have hmean2 : |(∑ i : Fin n, y i) / 2| ≤ A := by
        rw [hysum]
        have hval : (-1 / r) / 2 = -(1 / (2 * r)) := by
          field_simp [hr.ne']
        rw [hval, abs_neg, abs_of_pos (by positivity : 0 < 1 / (2 * r))]
        exact hmean
      have hsub : {p : Equiv.Perm (Fin n) |
            ∃ t : I, √((∑ i : Fin n, y i ^ 2) / 8) ≤
              |permutedPath y p t - (∑ i : Fin n, y i) / 2|} ⊆
          Prod.mk x ⁻¹' Sup := by
        rintro p ⟨t, ht⟩
        have hq8 : 4 * A ^ 2 < (∑ i : Fin n, y i ^ 2) / 8 := by linarith
        have hsqrt : 2 * A < √((∑ i : Fin n, y i ^ 2) / 8) := by
          have hsq : (2 * A) ^ 2 < (∑ i : Fin n, y i ^ 2) / 8 := by
            rw [mul_pow]
            linarith
          have hsqrt' : √((2 * A) ^ 2) < √((∑ i : Fin n, y i ^ 2) / 8) :=
            Real.sqrt_lt_sqrt (sq_nonneg _) hsq
          rwa [Real.sqrt_sq (by linarith : 0 ≤ 2 * A)] at hsqrt'
        have habs : A < |permutedPath y p t| := by
          have htri : |permutedPath y p t - (∑ i : Fin n, y i) / 2| ≤
              |permutedPath y p t| + |(∑ i : Fin n, y i) / 2| := by
            simpa [sub_eq_add_neg, abs_neg] using
              abs_add_le (permutedPath y p t) (-((∑ i : Fin n, y i) / 2))
          have h2 : 2 * A < |permutedPath y p t - (∑ i : Fin n, y i) / 2| :=
            lt_of_lt_of_le hsqrt ht
          linarith
        have harr_fun : (arrangedPath r (x, p) : I → ℝ) = permutedPath y p := by
          simpa [y] using congrArg (fun f : D 1 ℝ => (f : I → ℝ))
            (arrangedPath_eq_permutedPath r (x, p))
        refine ⟨t, ?_⟩
        rw [congrFun harr_fun t]
        exact habs
      exact le_trans (henergy y) (measure_mono hsub)
    · have hind : (Aset.indicator (1 : (Fin n → ℕ) → ENNReal)) x = 0 := by simp [hxA]
      rw [hind, mul_zero]
      exact zero_le
  calc
    ENNReal.ofReal c * ν Aset
        = ∫⁻ x, ENNReal.ofReal c * (Aset.indicator (1 : (Fin n → ℕ) → ENNReal)) x ∂ν := by
          have hAmeas : MeasurableSet Aset := MeasurableSet.of_discrete
          have hindmeas : Measurable (Aset.indicator (1 : (Fin n → ℕ) → ENNReal)) :=
            measurable_const.indicator hAmeas
          rw [lintegral_const_mul _ hindmeas, lintegral_indicator_one hAmeas]
    _ ≤ ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n)))
          (Prod.mk x ⁻¹' Sup) ∂ν := lintegral_mono_ae hpoint


private lemma arrangedLaw_le_of_ae_cond {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν]
    (S T : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)))
    (h : ∀ᵐ x ∂ν,
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' S) ≤
        uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' T)) :
    arrangedLaw ν S ≤ arrangedLaw ν T := by
  rw [arrangedLaw_apply_lintegral ν S, arrangedLaw_apply_lintegral ν T]
  exact lintegral_mono_ae h

private lemma arrangedLaw_le_add_of_ae {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν]
    (S A B : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)))
    (h : ∀ᵐ x ∂ν,
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' S) ≤
        uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' A) +
          uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' B)) :
    arrangedLaw ν S ≤ arrangedLaw ν A + arrangedLaw ν B := by
  classical
  rw [arrangedLaw_apply_lintegral ν S, arrangedLaw_apply_lintegral ν A,
    arrangedLaw_apply_lintegral ν B]
  have hAmeas : Measurable (fun x : Fin n → ℕ =>
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' A)) :=
    measurable_measure_prodMk_left (MeasurableSet.of_discrete)
  calc
    ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' S) ∂ν
        ≤ ∫⁻ x, (uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' A) +
            uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' B)) ∂ν :=
          lintegral_mono_ae h
    _ = (∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' A) ∂ν) +
          ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' B) ∂ν := by
          rw [lintegral_add_left hAmeas]

private lemma arrangedLaw_le_ofReal_of_triangle {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν]
    (E A B : Set ((Fin n → ℕ) × Equiv.Perm (Fin n))) {η : ℝ} (hη : 0 ≤ η)
    (hE : arrangedLaw ν E ≤ arrangedLaw ν A + arrangedLaw ν B)
    (hA : arrangedLaw ν A ≤ ENNReal.ofReal (η / 2))
    (hB : arrangedLaw ν B ≤ ENNReal.ofReal (η / 2)) :
    arrangedLaw ν E ≤ ENNReal.ofReal η := by
  calc
    arrangedLaw ν E ≤ arrangedLaw ν A + arrangedLaw ν B := hE
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hA hB
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_add (by linarith : (0 : ℝ) ≤ η / 2)
        (by linarith : (0 : ℝ) ≤ η / 2)]
      congr 1
      ring

/-- If the paths are bounded with high probability, so is the sum of the squares of the rescaled steps. -/
theorem arrangedLaw_energy_cancel {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν] {c η r A : ℝ} (hcpos : 0 < c)
    (henergy : ∀ {m : ℕ} (y : Fin m → ℝ),
      ENNReal.ofReal c ≤ uniformOn (univ : Set (Equiv.Perm (Fin m)))
        {p | ∃ t : I, √((∑ i, y i ^ 2) / 8) ≤
          |permutedPath y p t - (∑ i, y i) / 2|})
    (hrpos : 0 < r) (hApos : 0 < A) (hr_mean : 1 / (2 * r) ≤ A)
    (hsum : ∀ᵐ x ∂ν, ∑ i, x i + 1 = n)
    (hsup : arrangedLaw ν {ω | ∃ u : I, A < |arrangedPath r ω u|} ≤
      ENNReal.ofReal (c * η / 2)) :
    arrangedLaw ν {ω | 32 * A ^ 2 <
        ∑ i : Fin n, (((ω.1 i : ℝ) - 1) / r) ^ 2} ≤ ENNReal.ofReal (η / 2) := by
  have hEne := arrangedLaw_energy_gt_le_sup ν (c := c) (r := r) (A := A)
    henergy hrpos hApos hr_mean hsum
  have hQle : ENNReal.ofReal c * arrangedLaw ν
      {ω | 32 * A ^ 2 < ∑ i : Fin n, (((ω.1 i : ℝ) - 1) / r) ^ 2} ≤
      ENNReal.ofReal (c * η / 2) := hEne.trans hsup
  have hcENN0 : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hcpos
  have hcENNtop : ENNReal.ofReal c ≠ (⊤ : ENNReal) := ENNReal.ofReal_ne_top
  have h1 : ENNReal.ofReal c * arrangedLaw ν
        {ω | 32 * A ^ 2 < ∑ i : Fin n, (((ω.1 i : ℝ) - 1) / r) ^ 2} ≤
      ENNReal.ofReal c * ENNReal.ofReal (η / 2) := by
    have hEq : ENNReal.ofReal (c * η / 2) =
        ENNReal.ofReal c * ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_mul hcpos.le]
      have hreal : c * η / 2 = c * (η / 2) := by ring
      rw [hreal]
    exact hQle.trans_eq hEq
  exact (ENNReal.mul_le_mul_iff_right hcENN0 hcENNtop).mp h1

private lemma list_map_cast_sub_one_aux (l : List ℕ) :
    List.map (fun k : ℤ => k - 1) (List.flatMap (fun a : ℕ => [(a : ℤ)]) l) =
      l.map (fun k : ℕ => (k : ℤ) - 1) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- If the paths are bounded with high probability, so is the rescaled excess of the records. -/
theorem arrangedLaw_recordExcess_gt_le_sup {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν] {r κ : ℝ} (hr : 0 < r) (hκ : 0 < κ)
    (hsum : ∀ᵐ x ∂ν, ∑ i, x i + 1 = n) :
    arrangedLaw ν {ω | κ * r < recordExcess (arrangedRecords ω.1 ω.2)} ≤
      2 * arrangedLaw ν {ω | ∃ u : I, κ / 2 < |arrangedPath r ω u|} := by
  classical
  let S : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | κ * r < recordExcess (arrangedRecords ω.1 ω.2)}
  let T : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | ∃ u : I, κ / 2 < |arrangedPath r ω u|}
  have hcond : ∀ᵐ x ∂ν,
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' S) ≤
        ENNReal.ofReal 0 + 2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
          (Prod.mk x ⁻¹' T) := by
    filter_upwards [hsum] with x hx
    have hn : 0 < n := by
      have hs : 0 ≤ ∑ i, x i := Nat.zero_le _
      omega
    let μ := uniformOn (univ : Set (Equiv.Perm (Fin n)))
    have hpt : μ (Prod.mk x ⁻¹' S) ≤
        2 * μ {p : Equiv.Perm (Fin n) |
          κ * r < 2 * ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum} := by
      simpa [μ, S] using measure_lt_recordExcess_le x hx (κ * r)
    have hsubset : {p : Equiv.Perm (Fin n) |
          κ * r < 2 * ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum} ⊆
        Prod.mk x ⁻¹' T := by
      intro p hp
      let k : ℕ → ℕ := arrangedWord x p
      let Lp : List ℕ := List.ofFn fun i : Fin n => x (p i)
      obtain ⟨j, hjlen, hsumZ⟩ := exists_sum_recordRanks_eq Lp
      have hjle : j ≤ n := by simpa [Lp] using hjlen
      have hsumR : ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum =
          (wordWalk k j : ℝ) := by
        have hcast1 : ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum =
            ((((arrangedRecords x p).map fun q => (q.2 : ℤ)).sum : ℤ) : ℝ) := by
          simp [List.map_map, Function.comp_def]
        have hsumZ' : (((recordRanks 0 Lp).map fun q => (q.2 : ℤ)).sum) =
            ((Lp.take j).map fun a : ℕ => (a : ℤ) - 1).sum := by
          rw [hsumZ]
          simp only [List.bind_eq_flatMap, List.pure_def]
          rw [list_map_cast_sub_one_aux]
        rw [hcast1]
        change ((((recordRanks 0 Lp).map fun q => (q.2 : ℤ)).sum : ℤ) : ℝ) = _
        rw [hsumZ']
        have htake := sum_take_arrangedWord_eq_wordWalk x p j hjle
        simpa [Lp, k] using congrArg (fun z : ℤ => (z : ℝ)) htake
      have hlt : κ * r < 2 * (wordWalk k j : ℝ) := by simpa [hsumR] using hp
      have hdiv : κ / 2 < (wordWalk k j : ℝ) / r := by
        have hmul : (κ / 2) * r < (wordWalk k j : ℝ) := by linarith
        exact (lt_div_iff₀ hr).mpr hmul
      obtain ⟨u, hu⟩ := exists_time_wordPath_eq hn r k hjle
      have hpos : 0 < (wordWalk k j : ℝ) / r := by
        have : 0 < κ / 2 := by positivity
        exact lt_trans this hdiv
      have harr : arrangedPath r (x, p) u = wordPath n r k u := rfl
      refine ⟨u, ?_⟩
      rw [harr, hu, abs_of_pos hpos]
      exact hdiv
    calc
      ENNReal.ofReal 0 + 2 * μ (Prod.mk x ⁻¹' T)
          = 2 * μ (Prod.mk x ⁻¹' T) := by simp
      _ ≥ 2 * μ {p : Equiv.Perm (Fin n) |
            κ * r < 2 * ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum} := by
            gcongr
      _ ≥ μ (Prod.mk x ⁻¹' S) := hpt
  have hLE := arrangedLaw_le_ofReal_add_two_mul ν S T 0 (by simpa using hcond)
  simpa [S, T] using hLE


/-- For random rows of degrees with sum one less than their number, arranged uniformly, whose rescaled
paths are bounded in probability, the variance code at two fixed times is close in probability to the code
of the path with a small cutoff and coefficient `1/3`. -/
theorem exists_eventually_measure_wordLabelVar_sub_le (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    {s t : I} (hst : s ≤ t) {l η : ℝ} (hl : 0 < l) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | l < |wordLabelVar (arrangedWord ω.1 ω.2) ⌊(N j : ℝ) * s⌋₊ ⌊(N j : ℝ) * t⌋₊ / r j -
        cutoffCode varCost (1 / 3) ε (arrangedPath (r j) ω) s t|} ≤ ENNReal.ofReal η := by
  classical
  obtain ⟨c, hcpos, henergy⟩ := exists_le_measure_permutedPath_energy
  set lam : ℝ := l / 4
  have hlam : 0 < lam := by positivity
  obtain ⟨Aκ0, hAκ0⟩ := hbdd (η / 16) (by positivity)
  set κ : ℝ := max (2 * Aκ0) 2
  have hκpos : 0 < κ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hκA : Aκ0 ≤ κ / 2 := by
    have := le_max_left (2 * Aκ0) 2
    linarith
  have hsupκ : ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | ∃ u : I, κ / 2 < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal (η / 16) := by
    filter_upwards [hAκ0] with j hj
    refine le_trans ?_ hj
    apply measure_mono
    rintro ω ⟨u, hu⟩
    exact ⟨u, lt_of_le_of_lt hκA hu⟩
  obtain ⟨AE0, hAE0⟩ := hbdd (c * η / 2) (by positivity)
  set A : ℝ := max AE0 1
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAEle : AE0 ≤ A := le_max_left _ _
  have hsupE : ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal (c * η / 2) := by
    filter_upwards [hAE0] with j hj
    refine le_trans ?_ hj
    apply measure_mono
    rintro ω ⟨u, hu⟩
    exact ⟨u, lt_of_le_of_lt hAEle hu⟩
  set ε₀ : ℝ := min (lam / 12) ((η / 4) * lam ^ 2 / (288 * κ))
  have hε₀pos : 0 < ε₀ := by
    apply lt_min
    · positivity
    · positivity
  refine ⟨ε₀, hε₀pos, ?_⟩
  intro ε hε hεlt
  have hε_lam : ε < lam / 12 := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε_eta : ε < (η / 4) * lam ^ 2 / (288 * κ) :=
    lt_of_lt_of_le hεlt (min_le_right _ _)
  let Rmin : ℝ := max (1 / (2 * A)) (max (1 / ε) (max (6 / lam) (32 * A ^ 2 / (lam * ε ^ 2))))
  have hR1 : 1 / (2 * A) ≤ Rmin := le_max_left _ _
  have hR2 : 1 / ε ≤ Rmin := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR3 : 6 / lam ≤ Rmin :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hR4 : 32 * A ^ 2 / (lam * ε ^ 2) ≤ Rmin :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  filter_upwards [hr.eventually (eventually_ge_atTop Rmin), hsupκ, hsupE] with j hRj hsupκj hsupEj
  have hrpos : 0 < r j := by
    have heps : 0 < 1 / ε := by positivity
    have hle : 1 / ε ≤ r j := le_trans hR2 hRj
    linarith
  have hr_mean : 1 / (2 * r j) ≤ A := by
    have h2A : 0 < 2 * A := by positivity
    have hle : 1 / (2 * A) ≤ r j := le_trans hR1 hRj
    have hprod : 1 ≤ (2 * A) * r j := by
      have hm := mul_le_mul_of_nonneg_left hle h2A.le
      have hcancel : (2 * A) * (1 / (2 * A)) = 1 := by field_simp [hApos.ne']
      rwa [hcancel] at hm
    rw [div_le_iff₀ (by positivity : 0 < 2 * r j)]
    nlinarith
  have hr_inv_le : 1 / r j ≤ ε := by
    have hle : 1 / ε ≤ r j := le_trans hR2 hRj
    have h := one_div_le_one_div_of_le (by positivity : 0 < 1 / ε) hle
    simpa [one_div_one_div] using h
  have hB_le_lam : ((⌊ε * r j + 1⌋₊ : ℕ) : ℝ) ≤ lam * r j / 3 := by
    have hfloor := Nat.floor_le (by positivity : (0 : ℝ) ≤ ε * r j + 1)
    have hεr : ε * r j ≤ lam * r j / 12 := by
      have := mul_le_mul_of_nonneg_right hε_lam.le hrpos.le
      nlinarith
    have h1 : 1 ≤ lam * r j / 6 := by
      have hle : 6 / lam ≤ r j := le_trans hR3 hRj
      have hm := mul_le_mul_of_nonneg_left hle hlam.le
      have hcancel : lam * (6 / lam) = 6 := by field_simp [hlam.ne']
      have hm' : 6 ≤ lam * r j := by simpa [hcancel] using hm
      linarith
    nlinarith
  let n := N j
  let rj := r j
  let B := ⌊ε * rj + 1⌋₊
  let S := ⌊(n : ℝ) * (s : ℝ)⌋₊
  let T := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hST : S ≤ T := by
    dsimp [S, T]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
  have hT : T ≤ n := by
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hmul : (n : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg n)
    have hfloor := Nat.floor_mono hmul
    simpa [T] using hfloor
  let E : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | l < |wordLabelVar (arrangedWord ω.1 ω.2) S T / rj -
      cutoffCode varCost (1 / 3) ε (arrangedPath rj ω) s t|}
  let Asmall : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | lam * rj ≤ |smallVarianceError B (arrangedWord ω.1 ω.2) S T|}
  let Alarge : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | lam * rj <
      (((Finset.range T).filter fun i => B < arrangedWord ω.1 ω.2 i).card : ℝ)}
  let Excess : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | κ * rj < recordExcess (arrangedRecords ω.1 ω.2)}
  let Supκ : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | ∃ u : I, κ / 2 < |arrangedPath rj ω u|}
  let Qevent : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | 32 * A ^ 2 < ∑ i : Fin n, (((ω.1 i : ℝ) - 1) / rj) ^ 2}
  let SupA : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | ∃ u : I, A < |arrangedPath rj ω u|}
  have hE_sub : ∀ᵐ x ∂ν j,
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' E) ≤
        uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' Asmall) +
          uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' Alarge) := by
    filter_upwards [hsum j] with x hx
    have hsub : Prod.mk x ⁻¹' E ⊆ Prod.mk x ⁻¹' Asmall ∪ Prod.mk x ⁻¹' Alarge := by
      intro p hp
      by_contra hnot
      obtain ⟨hns, hnl⟩ := not_or.mp hnot
      have hns' : ¬ lam * rj ≤ |smallVarianceError B (arrangedWord x p) S T| := by
        simpa [Asmall] using hns
      have hnl' : ¬ lam * rj < ((((Finset.range T).filter fun i =>
            B < arrangedWord x p i).card : ℝ)) := by
        simpa [Alarge] using hnl
      have hsmall_lt : |smallVarianceError B (arrangedWord x p) S T| < lam * rj :=
        lt_of_not_ge hns'
      have hlarge_le : ((((Finset.range T).filter fun i =>
            B < arrangedWord x p i).card : ℝ)) ≤ lam * rj := le_of_not_gt hnl'
      have hp' : l < |wordLabelVar (arrangedWord x p) S T / rj -
            cutoffCode varCost (1 / 3) ε (arrangedPath rj (x, p)) s t| := by
        simpa [E] using hp
      have hineq := abs_wordLabelVar_sub_cutoffCode_le n hrpos (arrangedWord x p) hst hε hT
      have hineq' : |wordLabelVar (arrangedWord x p) S T / rj -
            cutoffCode varCost (1 / 3) ε (arrangedPath rj (x, p)) s t| ≤
          (|smallVarianceError B (arrangedWord x p) S T| +
            3 * (((Finset.range T).filter fun i =>
              B < arrangedWord x p i).card : ℝ)) / rj := by
        simpa [S, T, B, rj, arrangedPath, n] using hineq
      have hmul := mul_le_mul_of_nonneg_right hineq' hrpos.le
      have hcancel : ((|smallVarianceError B (arrangedWord x p) S T| +
            3 * (((Finset.range T).filter fun i =>
              B < arrangedWord x p i).card : ℝ)) / rj) * rj =
          |smallVarianceError B (arrangedWord x p) S T| +
            3 * (((Finset.range T).filter fun i =>
              B < arrangedWord x p i).card : ℝ) :=
        div_mul_cancel₀ _ hrpos.ne'
      rw [hcancel] at hmul
      have h4lam : 4 * lam = l := by dsimp [lam]; ring
      have hltnum : |smallVarianceError B (arrangedWord x p) S T| +
            3 * (((Finset.range T).filter fun i =>
              B < arrangedWord x p i).card : ℝ) < l * rj := by
        nlinarith
      have hltprod : |wordLabelVar (arrangedWord x p) S T / rj -
            cutoffCode varCost (1 / 3) ε (arrangedPath rj (x, p)) s t| * rj < l * rj :=
        lt_of_le_of_lt hmul hltnum
      have hlt : |wordLabelVar (arrangedWord x p) S T / rj -
            cutoffCode varCost (1 / 3) ε (arrangedPath rj (x, p)) s t| < l :=
        lt_of_mul_lt_mul_right hltprod hrpos.le
      exact (lt_asymm hp' hlt)
    exact le_trans (measure_mono hsub) (measure_union_le _ _)
  have hE_bound : arrangedLaw (ν j) E ≤ arrangedLaw (ν j) Asmall + arrangedLaw (ν j) Alarge :=
    arrangedLaw_le_add_of_ae (ν j) E Asmall Alarge hE_sub
  have hAlarge_le : arrangedLaw (ν j) Alarge ≤ arrangedLaw (ν j) Qevent := by
    apply arrangedLaw_le_of_ae_cond
    filter_upwards [hsum j] with x hx
    apply measure_mono
    intro p hp
    have hM : lam * rj < ((((Finset.range T).filter fun i =>
        B < arrangedWord x p i).card : ℝ)) := hp
    have hMgap := card_large_mul_sq_le_energy hrpos hε x p hT
    have hMgap' : lam * rj * ε ^ 2 <
        ∑ i : Fin n, (((x i : ℝ) - 1) / rj) ^ 2 := by
      have heps2 : 0 < ε ^ 2 := by positivity
      have hMeps : lam * rj * ε ^ 2 <
          ((((Finset.range T).filter fun i =>
            B < arrangedWord x p i).card : ℝ)) * ε ^ 2 :=
        mul_lt_mul_of_pos_right hM heps2
      have hq : ((((Finset.range T).filter fun i =>
            B < arrangedWord x p i).card : ℝ)) * ε ^ 2 ≤
          ∑ i : Fin n, (((x i : ℝ) - 1) / rj) ^ 2 := by
        simpa [B, rj, arrangedWord] using hMgap
      exact lt_of_lt_of_le hMeps hq
    have hrge : 32 * A ^ 2 / (lam * ε ^ 2) ≤ rj := le_trans hR4 hRj
    have hlamε : 0 < lam * ε ^ 2 := by positivity
    have h32 : 32 * A ^ 2 ≤ lam * ε ^ 2 * rj := by
      have hm := mul_le_mul_of_nonneg_left hrge hlamε.le
      have hcancel : (lam * ε ^ 2) * (32 * A ^ 2 / (lam * ε ^ 2)) = 32 * A ^ 2 := by
        field_simp [hlam.ne', hε.ne']
      rwa [hcancel] at hm
    have h32' : 32 * A ^ 2 ≤ lam * rj * ε ^ 2 := by
      calc
        32 * A ^ 2 ≤ lam * ε ^ 2 * rj := h32
        _ = lam * rj * ε ^ 2 := by ring
    have hq32 : 32 * A ^ 2 < ∑ i : Fin n, (((x i : ℝ) - 1) / rj) ^ 2 :=
      lt_of_le_of_lt h32' hMgap'
    change 32 * A ^ 2 < ∑ i : Fin n, (((x i : ℝ) - 1) / rj) ^ 2
    exact hq32
  have hSmall_cond : ∀ᵐ x ∂ν j,
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' Asmall) ≤
        ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (lam * rj) ^ 2) +
          2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' Excess) := by
    filter_upwards [hsum j] with x hx
    have hlpos : 0 < lam * rj := mul_pos hlam hrpos
    have hBfrac : (B : ℝ) ≤ (lam * rj) / 3 := by
      simpa [B, rj] using hB_le_lam
    have h := measure_smallVarianceError_le (n := n) x hx hST hT (B := B) (K := κ * rj)
      (l := lam * rj) hlpos hBfrac
    simpa [Asmall, Excess, B, S, T, rj] using h
  have hSmall1 : arrangedLaw (ν j) Asmall ≤
      ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (lam * rj) ^ 2) +
        2 * arrangedLaw (ν j) Excess :=
    arrangedLaw_le_ofReal_add_two_mul (ν j) Asmall Excess _ hSmall_cond
  have hRec := arrangedLaw_recordExcess_gt_le_sup (ν j) (r := rj) (κ := κ)
    hrpos hκpos (hsum j)
  have hSmall2 : arrangedLaw (ν j) Asmall ≤
      ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (lam * rj) ^ 2) +
        4 * arrangedLaw (ν j) Supκ := by
    have hRec' : arrangedLaw (ν j) Excess ≤ 2 * arrangedLaw (ν j) Supκ := by
      simpa [Excess, Supκ, rj] using hRec
    calc
      arrangedLaw (ν j) Asmall
          ≤ ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (lam * rj) ^ 2) +
              2 * arrangedLaw (ν j) Excess := hSmall1
      _ ≤ ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (lam * rj) ^ 2) +
            2 * (2 * arrangedLaw (ν j) Supκ) := by gcongr
      _ = ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (lam * rj) ^ 2) +
            4 * arrangedLaw (ν j) Supκ := by
          have h2 : 2 * (2 * arrangedLaw (ν j) Supκ) =
              4 * arrangedLaw (ν j) Supκ := by
            have h22 : (2 : ENNReal) * 2 = 4 := by norm_num
            calc
              2 * (2 * arrangedLaw (ν j) Supκ)
                  = (2 * 2) * arrangedLaw (ν j) Supκ := (mul_assoc _ _ _).symm
              _ = 4 * arrangedLaw (ν j) Supκ := by rw [h22]
          rw [h2]
  have hBdiv : (B : ℝ) / rj ≤ 2 * ε := by
    have hfloor := Nat.floor_le (by positivity : (0 : ℝ) ≤ ε * rj + 1)
    have h1 : 1 ≤ ε * rj := by
      have hm := mul_le_mul_of_nonneg_right hr_inv_le hrpos.le
      have hcancel : (1 / rj) * rj = 1 := one_div_mul_cancel hrpos.ne'
      rwa [hcancel] at hm
    rw [div_le_iff₀ hrpos]
    nlinarith
  have hC_le : 144 * (B : ℝ) * (κ * rj) / (lam * rj) ^ 2 ≤ η / 4 := by
    have hCeq : 144 * (B : ℝ) * (κ * rj) / (lam * rj) ^ 2 =
        (144 * κ / lam ^ 2) * ((B : ℝ) / rj) := by
      field_simp [hrpos.ne', hlam.ne']
    rw [hCeq]
    have hcoeff : 0 ≤ 144 * κ / lam ^ 2 := by positivity
    have h1 : (144 * κ / lam ^ 2) * ((B : ℝ) / rj) ≤
        (144 * κ / lam ^ 2) * (2 * ε) :=
      mul_le_mul_of_nonneg_left hBdiv hcoeff
    have h2 : (144 * κ / lam ^ 2) * (2 * ε) ≤ η / 4 := by
      have hcoefpos : 0 < 288 * κ / lam ^ 2 := by positivity
      have hm := mul_le_mul_of_nonneg_left (le_of_lt hε_eta) hcoefpos.le
      have hleft : (288 * κ / lam ^ 2) * ((η / 4) * lam ^ 2 / (288 * κ)) = η / 4 := by
        field_simp [hκpos.ne', hlam.ne']
      have hright : (288 * κ / lam ^ 2) * ε = (144 * κ / lam ^ 2) * (2 * ε) := by ring
      rwa [hleft, hright] at hm
    exact le_trans h1 h2
  have hSmall_final : arrangedLaw (ν j) Asmall ≤ ENNReal.ofReal (η / 2) := by
    have h4sup : (4 : ENNReal) * arrangedLaw (ν j) Supκ ≤ ENNReal.ofReal (η / 4) := by
      calc
        (4 : ENNReal) * arrangedLaw (ν j) Supκ
            ≤ 4 * ENNReal.ofReal (η / 16) := by
              have hsupκ' : arrangedLaw (ν j) Supκ ≤ ENNReal.ofReal (η / 16) := by
                simpa [Supκ, rj] using hsupκj
              gcongr
        _ = ENNReal.ofReal (η / 4) := by
              rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num]
              rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
              congr 1
              ring
    have hsmall_le := hSmall2
    have hsum_bound : arrangedLaw (ν j) Asmall ≤
        ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by
      calc
        arrangedLaw (ν j) Asmall
            ≤ ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (lam * rj) ^ 2) +
                4 * arrangedLaw (ν j) Supκ := hsmall_le
        _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by
              gcongr
    have hadd_eq : ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) =
        ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    simpa [hadd_eq] using hsum_bound
  have hQle : ENNReal.ofReal c * arrangedLaw (ν j) Qevent ≤
      ENNReal.ofReal (c * η / 2) := by
    have hEne := arrangedLaw_energy_gt_le_sup (ν j) (c := c) (r := rj) (A := A)
      henergy hrpos hApos hr_mean (hsum j)
    have hEne' : ENNReal.ofReal c * arrangedLaw (ν j) Qevent ≤
        arrangedLaw (ν j) SupA := by
      simpa only [Qevent, SupA] using hEne
    have hsupEj' : arrangedLaw (ν j) SupA ≤ ENNReal.ofReal (c * η / 2) := by
      simpa only [SupA, rj] using hsupEj
    exact hEne'.trans hsupEj' 
  have hAlarge_final : arrangedLaw (ν j) Alarge ≤ ENNReal.ofReal (η / 2) := by
    have hcENN0 : ENNReal.ofReal c ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hcpos
    have hcENNtop : ENNReal.ofReal c ≠ (⊤ : ENNReal) := ENNReal.ofReal_ne_top
    have hcancel : arrangedLaw (ν j) Qevent ≤ ENNReal.ofReal (η / 2) := by
      have h1 : ENNReal.ofReal c * arrangedLaw (ν j) Qevent ≤
          ENNReal.ofReal c * ENNReal.ofReal (η / 2) := by
        have hEq : ENNReal.ofReal (c * η / 2) =
            ENNReal.ofReal c * ENNReal.ofReal (η / 2) := by
          rw [← ENNReal.ofReal_mul hcpos.le]
          have hreal : c * η / 2 = c * (η / 2) := by ring
          rw [hreal]
        exact hQle.trans_eq hEq
      exact (ENNReal.mul_le_mul_iff_right hcENN0 hcENNtop).mp h1
    exact le_trans hAlarge_le (le_trans hcancel (le_rfl))
  have hE_final : arrangedLaw (ν j) E ≤ ENNReal.ofReal η :=
    arrangedLaw_le_ofReal_of_triangle (ν j) E Asmall Alarge hη.le hE_bound hSmall_final hAlarge_final
  simpa only [E, S, T, rj, n] using hE_final

/-- If moreover the degrees larger than `1` are at least `d j`, where `d j` tends to infinity, the distance
code is close in probability to the code of the path with a small cutoff and coefficient `1/2`. -/
theorem exists_eventually_measure_wordLoopDist_sub_le (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hdeg : ∀ j, ∀ᵐ x ∂ν j, ∀ i, x i ≤ 1 ∨ d j ≤ x i)
    {s t : I} (hst : s ≤ t) {l η : ℝ} (hl : 0 < l) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | l < |wordLoopDist (arrangedWord ω.1 ω.2) ⌊(N j : ℝ) * s⌋₊ ⌊(N j : ℝ) * t⌋₊ / r j -
        cutoffCode distCost (1 / 2) ε (arrangedPath (r j) ω) s t|} ≤ ENNReal.ofReal η := by
  classical
  obtain ⟨c, hcpos, henergy⟩ := exists_le_measure_permutedPath_energy
  set lam : ℝ := l / 4
  have hlam : 0 < lam := by positivity
  obtain ⟨Aκ0, hAκ0⟩ := hbdd (η / 16) (by positivity)
  set κ : ℝ := max (2 * Aκ0) 2
  have hκpos : 0 < κ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hκA : Aκ0 ≤ κ / 2 := by
    have := le_max_left (2 * Aκ0) 2
    linarith
  have hsupκ : ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | ∃ u : I, κ / 2 < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal (η / 16) := by
    filter_upwards [hAκ0] with j hj
    refine le_trans ?_ hj
    apply measure_mono
    rintro ω ⟨u, hu⟩
    exact ⟨u, lt_of_le_of_lt hκA hu⟩
  obtain ⟨AE0, hAE0⟩ := hbdd (c * η / 2) (by positivity)
  set A : ℝ := max AE0 1
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAEle : AE0 ≤ A := le_max_left _ _
  have hsupE : ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal (c * η / 2) := by
    filter_upwards [hAE0] with j hj
    refine le_trans ?_ hj
    apply measure_mono
    rintro ω ⟨u, hu⟩
    exact ⟨u, lt_of_le_of_lt hAEle hu⟩
  set ε₀ : ℝ := min (lam / 12) ((η / 4) * lam ^ 2 / (288 * κ))
  have hε₀pos : 0 < ε₀ := by
    apply lt_min
    · positivity
    · positivity
  refine ⟨ε₀, hε₀pos, ?_⟩
  intro ε hε hεlt
  have hε_lam : ε < lam / 12 := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε_eta : ε < (η / 4) * lam ^ 2 / (288 * κ) :=
    lt_of_lt_of_le hεlt (min_le_right _ _)
  let Rmin : ℝ := max (1 / (2 * A)) (max (1 / ε) (max (6 / lam) (32 * A ^ 2 / (lam * ε ^ 2))))
  have hR1 : 1 / (2 * A) ≤ Rmin := le_max_left _ _
  have hR2 : 1 / ε ≤ Rmin := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR3 : 6 / lam ≤ Rmin :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hR4 : 32 * A ^ 2 / (lam * ε ^ 2) ≤ Rmin :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  let Dmin : ℕ := Nat.ceil (κ / (2 * lam)) + 2
  filter_upwards [hd.eventually (eventually_ge_atTop Dmin),
    hr.eventually (eventually_ge_atTop Rmin), hsupκ, hsupE]
    with j hDge hRj hsupκj hsupEj
  have hrpos : 0 < r j := by
    have heps : 0 < 1 / ε := by positivity
    have hle : 1 / ε ≤ r j := le_trans hR2 hRj
    linarith
  have hr_mean : 1 / (2 * r j) ≤ A := by
    have h2A : 0 < 2 * A := by positivity
    have hle : 1 / (2 * A) ≤ r j := le_trans hR1 hRj
    have hprod : 1 ≤ (2 * A) * r j := by
      have hm := mul_le_mul_of_nonneg_left hle h2A.le
      have hcancel : (2 * A) * (1 / (2 * A)) = 1 := by field_simp [hApos.ne']
      rwa [hcancel] at hm
    rw [div_le_iff₀ (by positivity : 0 < 2 * r j)]
    nlinarith
  have hr_inv_le : 1 / r j ≤ ε := by
    have hle : 1 / ε ≤ r j := le_trans hR2 hRj
    have h := one_div_le_one_div_of_le (by positivity : 0 < 1 / ε) hle
    simpa [one_div_one_div] using h
  have hB_le_lam : ((⌊ε * r j + 1⌋₊ : ℕ) : ℝ) ≤ lam * r j / 3 := by
    have hfloor := Nat.floor_le (by positivity : (0 : ℝ) ≤ ε * r j + 1)
    have hεr : ε * r j ≤ lam * r j / 12 := by
      have := mul_le_mul_of_nonneg_right hε_lam.le hrpos.le
      nlinarith
    have h1 : 1 ≤ lam * r j / 6 := by
      have hle : 6 / lam ≤ r j := le_trans hR3 hRj
      have hm := mul_le_mul_of_nonneg_left hle hlam.le
      have hcancel : lam * (6 / lam) = 6 := by field_simp [hlam.ne']
      have hm' : 6 ≤ lam * r j := by simpa [hcancel] using hm
      linarith
    nlinarith
  have hD2 : 2 ≤ d j := by omega
  have hDpos : (0 : ℝ) < ((d j - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < d j - 1 by omega)
  have hDminus : κ / (2 * lam) ≤ ((d j - 1 : ℕ) : ℝ) := by
    have hceil : κ / (2 * lam) ≤ (Nat.ceil (κ / (2 * lam)) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (κ / (2 * lam)) : ℝ) ≤ ((d j - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show Nat.ceil (κ / (2 * lam)) ≤ d j - 1 by omega)
    linarith
  have hbias : κ * r j / (2 * ((d j - 1 : ℕ) : ℝ)) ≤ lam * r j := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * ((d j - 1 : ℕ) : ℝ))]
    have hle : κ ≤ 2 * lam * ((d j - 1 : ℕ) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hDminus (by positivity : 0 ≤ 2 * lam)
      have hcancel : (2 * lam) * (κ / (2 * lam)) = κ := by field_simp [hlam.ne']
      rwa [hcancel] at hm
    have hm := mul_le_mul_of_nonneg_right hle hrpos.le
    nlinarith
  let n := N j
  let rj := r j
  let B := ⌊ε * rj + 1⌋₊
  let S := ⌊(n : ℝ) * (s : ℝ)⌋₊
  let T := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have hST : S ≤ T := by
    dsimp [S, T]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
  have hT : T ≤ n := by
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hmul : (n : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left ht1 (Nat.cast_nonneg n)
    have hfloor := Nat.floor_mono hmul
    simpa [T] using hfloor
  let E : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | l < |wordLoopDist (arrangedWord ω.1 ω.2) S T / rj -
      cutoffCode distCost (1 / 2) ε (arrangedPath rj ω) s t|}
  let Asmall : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | 3 * lam * rj ≤ |smallDistanceError B (arrangedWord ω.1 ω.2) S T|}
  let Alarge : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | lam * rj <
      (((Finset.range T).filter fun i => B < arrangedWord ω.1 ω.2 i).card : ℝ)}
  let Excess : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | κ * rj < recordExcess (arrangedRecords ω.1 ω.2)}
  let Supκ : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | ∃ u : I, κ / 2 < |arrangedPath rj ω u|}
  let Qevent : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | 32 * A ^ 2 < ∑ i : Fin n, (((ω.1 i : ℝ) - 1) / rj) ^ 2}
  let SupA : Set ((Fin n → ℕ) × Equiv.Perm (Fin n)) :=
    {ω | ∃ u : I, A < |arrangedPath rj ω u|}
  have hE_sub : ∀ᵐ x ∂ν j,
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' E) ≤
        uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' Asmall) +
          uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' Alarge) := by
    filter_upwards [hsum j] with x hx
    have hsub : Prod.mk x ⁻¹' E ⊆ Prod.mk x ⁻¹' Asmall ∪ Prod.mk x ⁻¹' Alarge := by
      intro p hp
      by_contra hnot
      obtain ⟨hns, hnl⟩ := not_or.mp hnot
      have hns' : ¬ 3 * lam * rj ≤ |smallDistanceError B (arrangedWord x p) S T| := by
        simpa [Asmall] using hns
      have hnl' : ¬ lam * rj < ((((Finset.range T).filter fun i =>
            B < arrangedWord x p i).card : ℝ)) := by
        simpa [Alarge] using hnl
      have hsmall_lt : |smallDistanceError B (arrangedWord x p) S T| < 3 * lam * rj :=
        lt_of_not_ge hns'
      have hlarge_le : ((((Finset.range T).filter fun i =>
            B < arrangedWord x p i).card : ℝ)) ≤ lam * rj := le_of_not_gt hnl'
      have hp' : l < |wordLoopDist (arrangedWord x p) S T / rj -
            cutoffCode distCost (1 / 2) ε (arrangedPath rj (x, p)) s t| := by
        simpa [E] using hp
      have hineq := abs_wordLoopDist_sub_cutoffCode_le n hrpos (arrangedWord x p) hst hε hT
      have hineq' : |wordLoopDist (arrangedWord x p) S T / rj -
            cutoffCode distCost (1 / 2) ε (arrangedPath rj (x, p)) s t| ≤
          (|smallDistanceError B (arrangedWord x p) S T| +
            (((Finset.range T).filter fun i =>
              B < arrangedWord x p i).card : ℝ)) / rj := by
        simpa [S, T, B, rj, arrangedPath, n] using hineq
      have hmul := mul_le_mul_of_nonneg_right hineq' hrpos.le
      have hcancel : ((|smallDistanceError B (arrangedWord x p) S T| +
            (((Finset.range T).filter fun i =>
              B < arrangedWord x p i).card : ℝ)) / rj) * rj =
          |smallDistanceError B (arrangedWord x p) S T| +
            (((Finset.range T).filter fun i =>
              B < arrangedWord x p i).card : ℝ) :=
        div_mul_cancel₀ _ hrpos.ne'
      rw [hcancel] at hmul
      have h4lam : 4 * lam = l := by dsimp [lam]; ring
      have hltnum : |smallDistanceError B (arrangedWord x p) S T| +
            (((Finset.range T).filter fun i =>
              B < arrangedWord x p i).card : ℝ) < l * rj := by
        nlinarith
      have hltprod : |wordLoopDist (arrangedWord x p) S T / rj -
            cutoffCode distCost (1 / 2) ε (arrangedPath rj (x, p)) s t| * rj < l * rj :=
        lt_of_le_of_lt hmul hltnum
      have hlt : |wordLoopDist (arrangedWord x p) S T / rj -
            cutoffCode distCost (1 / 2) ε (arrangedPath rj (x, p)) s t| < l :=
        lt_of_mul_lt_mul_right hltprod hrpos.le
      exact (lt_asymm hp' hlt)
    exact le_trans (measure_mono hsub) (measure_union_le _ _)
  have hE_bound : arrangedLaw (ν j) E ≤ arrangedLaw (ν j) Asmall + arrangedLaw (ν j) Alarge :=
    arrangedLaw_le_add_of_ae (ν j) E Asmall Alarge hE_sub
  have hAlarge_le : arrangedLaw (ν j) Alarge ≤ arrangedLaw (ν j) Qevent := by
    apply arrangedLaw_le_of_ae_cond
    filter_upwards [hsum j] with x hx
    apply measure_mono
    intro p hp
    have hM : lam * rj < ((((Finset.range T).filter fun i =>
        B < arrangedWord x p i).card : ℝ)) := hp
    have hMgap := card_large_mul_sq_le_energy hrpos hε x p hT
    have hMgap' : lam * rj * ε ^ 2 <
        ∑ i : Fin n, (((x i : ℝ) - 1) / rj) ^ 2 := by
      have heps2 : 0 < ε ^ 2 := by positivity
      have hMeps : lam * rj * ε ^ 2 <
          ((((Finset.range T).filter fun i =>
            B < arrangedWord x p i).card : ℝ)) * ε ^ 2 :=
        mul_lt_mul_of_pos_right hM heps2
      have hq : ((((Finset.range T).filter fun i =>
            B < arrangedWord x p i).card : ℝ)) * ε ^ 2 ≤
          ∑ i : Fin n, (((x i : ℝ) - 1) / rj) ^ 2 := by
        simpa [B, rj, arrangedWord] using hMgap
      exact lt_of_lt_of_le hMeps hq
    have hrge : 32 * A ^ 2 / (lam * ε ^ 2) ≤ rj := le_trans hR4 hRj
    have hlamε : 0 < lam * ε ^ 2 := by positivity
    have h32 : 32 * A ^ 2 ≤ lam * ε ^ 2 * rj := by
      have hm := mul_le_mul_of_nonneg_left hrge hlamε.le
      have hcancel : (lam * ε ^ 2) * (32 * A ^ 2 / (lam * ε ^ 2)) = 32 * A ^ 2 := by
        field_simp [hlam.ne', hε.ne']
      rwa [hcancel] at hm
    have h32' : 32 * A ^ 2 ≤ lam * rj * ε ^ 2 := by
      calc
        32 * A ^ 2 ≤ lam * ε ^ 2 * rj := h32
        _ = lam * rj * ε ^ 2 := by ring
    have hq32 : 32 * A ^ 2 < ∑ i : Fin n, (((x i : ℝ) - 1) / rj) ^ 2 :=
      lt_of_le_of_lt h32' hMgap'
    change 32 * A ^ 2 < ∑ i : Fin n, (((x i : ℝ) - 1) / rj) ^ 2
    exact hq32
  have hSmall_cond : ∀ᵐ x ∂ν j,
      uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' Asmall) ≤
        ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (2 * lam * rj) ^ 2) +
          2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) (Prod.mk x ⁻¹' Excess) := by
    filter_upwards [hsum j, hdeg j] with x hx hxdeg
    have hlpos : 0 < 2 * lam * rj := by positivity
    have hBfrac : (B : ℝ) ≤ (2 * lam * rj) / 3 := by
      have hb : (B : ℝ) ≤ lam * rj / 3 := by simpa [B, rj] using hB_le_lam
      have : lam * rj / 3 ≤ (2 * lam * rj) / 3 := by
        have hpos : 0 ≤ lam * rj := by positivity
        nlinarith
      exact le_trans hb this
    have hbase := measure_smallDistanceError_le (n := n) x hx hST hT (B := B) (D := d j)
      hD2 hxdeg (κ * rj) (by positivity : 0 < 2 * lam * rj) hBfrac
    have hDcast : ((d j - 1 : ℕ) : ℝ) = (d j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d j)]
      norm_num
    have hcond : uniformOn (univ : Set (Equiv.Perm (Fin n)))
          (Prod.mk x ⁻¹' Asmall) ≤
          ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (2 * lam * rj) ^ 2) +
            2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
              (Prod.mk x ⁻¹' Excess) := by
      have hsub : Prod.mk x ⁻¹' Asmall ⊆
          {p : Equiv.Perm (Fin n) |
            (2 * lam * rj) + κ * rj / (2 * ((d j : ℝ) - 1)) ≤
              |smallDistanceError B (arrangedWord x p) S T|} := by
        intro p hp
        have hp' : 3 * lam * rj ≤
            |smallDistanceError B (arrangedWord x p) S T| := by simpa [Asmall] using hp
        have hbias' : κ * rj / (2 * ((d j : ℝ) - 1)) ≤ lam * rj := by
          rw [← hDcast]
          simpa [rj] using hbias
        show (2 * lam * rj) + κ * rj / (2 * ((d j : ℝ) - 1)) ≤
          |smallDistanceError B (arrangedWord x p) S T|
        linarith
      have hbase' := le_trans (measure_mono hsub) hbase
      simpa [Asmall, Excess, S, T, rj] using hbase'
    exact hcond
  have hSmall1 : arrangedLaw (ν j) Asmall ≤
      ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (2 * lam * rj) ^ 2) +
        2 * arrangedLaw (ν j) Excess :=
    arrangedLaw_le_ofReal_add_two_mul (ν j) Asmall Excess _ hSmall_cond
  have hRec := arrangedLaw_recordExcess_gt_le_sup (ν j) (r := rj) (κ := κ)
    hrpos hκpos (hsum j)
  have hSmall2 : arrangedLaw (ν j) Asmall ≤
      ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (2 * lam * rj) ^ 2) +
        4 * arrangedLaw (ν j) Supκ := by
    have hRec' : arrangedLaw (ν j) Excess ≤ 2 * arrangedLaw (ν j) Supκ := by
      simpa [Excess, Supκ, rj] using hRec
    calc
      arrangedLaw (ν j) Asmall
          ≤ ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (2 * lam * rj) ^ 2) +
              2 * arrangedLaw (ν j) Excess := hSmall1
      _ ≤ ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (2 * lam * rj) ^ 2) +
            2 * (2 * arrangedLaw (ν j) Supκ) := by gcongr
      _ = ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (2 * lam * rj) ^ 2) +
            4 * arrangedLaw (ν j) Supκ := by
          have h2 : 2 * (2 * arrangedLaw (ν j) Supκ) =
              4 * arrangedLaw (ν j) Supκ := by
            have h22 : (2 : ENNReal) * 2 = 4 := by norm_num
            calc
              2 * (2 * arrangedLaw (ν j) Supκ)
                  = (2 * 2) * arrangedLaw (ν j) Supκ := (mul_assoc _ _ _).symm
              _ = 4 * arrangedLaw (ν j) Supκ := by rw [h22]
          rw [h2]
  have hBdiv : (B : ℝ) / rj ≤ 2 * ε := by
    have hfloor := Nat.floor_le (by positivity : (0 : ℝ) ≤ ε * rj + 1)
    have h1 : 1 ≤ ε * rj := by
      have hm := mul_le_mul_of_nonneg_right hr_inv_le hrpos.le
      have hcancel : (1 / rj) * rj = 1 := one_div_mul_cancel hrpos.ne'
      rwa [hcancel] at hm
    rw [div_le_iff₀ hrpos]
    nlinarith
  have hC_le : 144 * (B : ℝ) * (κ * rj) / (2 * lam * rj) ^ 2 ≤ η / 4 := by
    have hCeq : 144 * (B : ℝ) * (κ * rj) / (2 * lam * rj) ^ 2 =
        (36 * κ / lam ^ 2) * ((B : ℝ) / rj) := by
      field_simp [hrpos.ne', hlam.ne']
      ring
    rw [hCeq]
    have hcoeff : 0 ≤ 36 * κ / lam ^ 2 := by positivity
    have h1 : (36 * κ / lam ^ 2) * ((B : ℝ) / rj) ≤
        (36 * κ / lam ^ 2) * (2 * ε) :=
      mul_le_mul_of_nonneg_left hBdiv hcoeff
    have h2 : (36 * κ / lam ^ 2) * (2 * ε) ≤ η / 4 := by
      have hcoefpos : 0 < 288 * κ / lam ^ 2 := by positivity
      have hm := mul_le_mul_of_nonneg_left (le_of_lt hε_eta) hcoefpos.le
      have hleft : (288 * κ / lam ^ 2) * ((η / 4) * lam ^ 2 / (288 * κ)) = η / 4 := by
        field_simp [hκpos.ne', hlam.ne']
      rw [hleft] at hm
      have hright : (36 * κ / lam ^ 2) * (2 * ε) = (72 * κ / lam ^ 2) * ε := by ring
      have hle : (72 * κ / lam ^ 2) * ε ≤ (288 * κ / lam ^ 2) * ε := by
        gcongr
        norm_num
      rw [hright]
      exact le_trans hle hm
    exact le_trans h1 h2
  have hSmall_final : arrangedLaw (ν j) Asmall ≤ ENNReal.ofReal (η / 2) := by
    have h4sup : (4 : ENNReal) * arrangedLaw (ν j) Supκ ≤ ENNReal.ofReal (η / 4) := by
      calc
        (4 : ENNReal) * arrangedLaw (ν j) Supκ
            ≤ 4 * ENNReal.ofReal (η / 16) := by
              have hsupκ' : arrangedLaw (ν j) Supκ ≤ ENNReal.ofReal (η / 16) := by
                simpa [Supκ, rj] using hsupκj
              gcongr
        _ = ENNReal.ofReal (η / 4) := by
              rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num]
              rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
              congr 1
              ring
    have hsum_bound : arrangedLaw (ν j) Asmall ≤
        ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by
      calc
        arrangedLaw (ν j) Asmall
            ≤ ENNReal.ofReal (144 * (B : ℝ) * (κ * rj) / (2 * lam * rj) ^ 2) +
                4 * arrangedLaw (ν j) Supκ := hSmall2
        _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by
              gcongr
    have hadd_eq : ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) =
        ENNReal.ofReal (η / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    simpa [hadd_eq] using hsum_bound
  have hAlarge_final : arrangedLaw (ν j) Alarge ≤ ENNReal.ofReal (η / 2) := by
    have hsupA : arrangedLaw (ν j) SupA ≤ ENNReal.ofReal (c * η / 2) := by
      simpa only [SupA, rj] using hsupEj
    have hQ := arrangedLaw_energy_cancel (ν j) (c := c) (η := η) (r := rj) (A := A)
      hcpos henergy hrpos hApos hr_mean (hsum j) hsupA
    have hQ' : arrangedLaw (ν j) Qevent ≤ ENNReal.ofReal (η / 2) := hQ
    exact hAlarge_le.trans hQ'
  have hE_final : arrangedLaw (ν j) E ≤ ENNReal.ofReal η :=
    arrangedLaw_le_ofReal_of_triangle (ν j) E Asmall Alarge hη.le hE_bound hSmall_final hAlarge_final
  simpa only [E, S, T, rj, n] using hE_final

end LevyMaps
