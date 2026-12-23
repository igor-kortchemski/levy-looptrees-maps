module

public import LevyMaps.Proofs.Theorem12.ReflectedWord
public import LevyMaps.Proofs.Theorem12.LargeCycleLimit
public import LevyMaps.Proofs.Theorem62.ZeroBridges
public import LevyMaps.Proofs.Levy.JumpSizes
public import LevyMaps.Proofs.Levy.BridgeMinimum
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# Reflection of the looptree distances at uniform times
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : ProbabilityMeasure (D 1 ℝ)}



/-! ### Auxiliary lemmas -/

private lemma residualGap_eq_zero_of_le {k : ℕ → ℕ} {a b i : ℕ}
    (hab : a ≤ b) (hbi : b ≤ i) : residualGap k a b i = 0 := by
  have hia : ¬ i < a := by omega
  have hib : ¬ i < b := by omega
  simp [residualGap, wordResidual, hia, hib]

private lemma residualGap_comm (k : ℕ → ℕ) (s t i : ℕ) :
    residualGap k s t i = residualGap k t s i := by
  simp [residualGap, abs_sub_comm]

private lemma wordLoopDist_eq_sum_range_of_le {k : ℕ → ℕ} {a b n : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) :
    wordLoopDist k a b =
      ∑ i ∈ Finset.range n,
        min (residualGap k a b i) ((k i : ℝ) - residualGap k a b i) := by
  rw [wordLoopDist]
  apply Finset.sum_subset (Finset.range_subset_range.mpr hbn)
  intro i _ hi
  have hbi : b ≤ i := by
    by_contra hlt
    exact hi (Finset.mem_range.mpr (Nat.lt_of_not_ge hlt))
  rw [residualGap_eq_zero_of_le hab hbi, sub_zero]
  simp

private lemma floor_mul_min_nat (n : ℕ) (x y : I) :
    ⌊(n : ℝ) * (min x y : I)⌋₊ =
      min ⌊(n : ℝ) * (x : ℝ)⌋₊ ⌊(n : ℝ) * (y : ℝ)⌋₊ := by
  have hmin : ((min x y : I) : ℝ) = min (x : ℝ) (y : ℝ) := Icc.coe_inf
  rw [hmin]
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · rw [min_eq_left hxy, min_eq_left]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg n))
  · rw [min_eq_right hyx, min_eq_right]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hyx (Nat.cast_nonneg n))

private lemma floor_mul_max_nat (n : ℕ) (x y : I) :
    ⌊(n : ℝ) * (max x y : I)⌋₊ =
      max ⌊(n : ℝ) * (x : ℝ)⌋₊ ⌊(n : ℝ) * (y : ℝ)⌋₊ := by
  have hmax : ((max x y : I) : ℝ) = max (x : ℝ) (y : ℝ) := Icc.coe_sup
  rw [hmax]
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · rw [max_eq_right hxy, max_eq_right]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg n))
  · rw [max_eq_left hyx, max_eq_left]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hyx (Nat.cast_nonneg n))

private lemma floor_mul_le_nat (n : ℕ) (x : I) :
    ⌊(n : ℝ) * (x : ℝ)⌋₊ ≤ n := by
  have hx : (n : ℝ) * (x : ℝ) ≤ (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left x.2.2 (Nat.cast_nonneg n)
  have h := Nat.floor_mono hx
  simpa using h

private def floorFin (n : ℕ) (hn : 0 < n) (x : I) : Fin n :=
  ⟨⌊(n : ℝ) * (x : ℝ)⌋₊ % n, Nat.mod_lt _ hn⟩

private lemma floorFin_val_of_lt_one {n : ℕ} (hn : 0 < n) {x : I} (hx : (x : ℝ) < 1) :
    (floorFin n hn x : ℕ) = ⌊(n : ℝ) * (x : ℝ)⌋₊ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : ⌊(n : ℝ) * (x : ℝ)⌋₊ < n := by
    rw [Nat.floor_lt (mul_nonneg hnpos.le x.2.1)]
    nlinarith [x.2.2]
  simp [floorFin, Nat.mod_eq_of_lt hlt]

private lemma measurable_floorFin (n : ℕ) (hn : 0 < n) :
    Measurable (floorFin n hn) := by
  have hg : Measurable (fun x : I => ⌊(n : ℝ) * (x : ℝ)⌋₊) := by
    apply Measurable.nat_floor
    exact measurable_const.mul measurable_subtype_coe
  have hmod : Measurable (fun k : ℕ => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)) :=
    measurable_of_countable _
  have hcomp : Measurable (fun x : I =>
      (⟨⌊(n : ℝ) * (x : ℝ)⌋₊ % n, Nat.mod_lt _ hn⟩ : Fin n)) := hmod.comp hg
  convert hcomp using 1
  funext x
  rfl

private def finLo (n : ℕ) (hn : 0 < n) (a : Fin n) : I :=
  ⟨(a : ℝ) / n, by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hale : (a : ℝ) ≤ n := by exact_mod_cast a.isLt.le
    exact unitInterval.div_mem (by positivity) hnpos.le hale⟩

private lemma finLo_val (n : ℕ) (hn : 0 < n) (a : Fin n) :
    ((finLo n hn a : I) : ℝ) = (a : ℝ) / n := rfl

private lemma floor_finLo (n : ℕ) (hn : 0 < n) (a : Fin n) :
    ⌊(n : ℝ) * ((finLo n hn a : I) : ℝ)⌋₊ = (a : ℕ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [finLo_val]
  have hmul : (n : ℝ) * ((a : ℝ) / n) = (a : ℝ) := by
    field_simp [hnpos.ne']
  rw [hmul, Nat.floor_natCast]

private def revFin (n : ℕ) (_hn : 0 < n) (a : Fin n) : Fin n :=
  ⟨n - 1 - a.val, by have := a.isLt; omega⟩

private lemma revFin_val (n : ℕ) (hn : 0 < n) (a : Fin n) :
    (revFin n hn a : ℕ) = n - 1 - a.val := rfl

private lemma floor_mul_one_sub {n : ℕ} (hn : 0 < n) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hxint : ∀ m : ℕ, (n : ℝ) * x ≠ m) :
    ⌊(n : ℝ) * (1 - x)⌋₊ = n - 1 - ⌊(n : ℝ) * x⌋₊ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  set k := ⌊(n : ℝ) * x⌋₊
  have hnx0 : 0 ≤ (n : ℝ) * x := mul_nonneg (Nat.cast_nonneg n) hx0
  have hk_le : (k : ℝ) ≤ (n : ℝ) * x := Nat.floor_le hnx0
  have hk_lt : (n : ℝ) * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hxlt : x < 1 := by
    rcases lt_or_eq_of_le hx1 with h | rfl
    · exact h
    · have := hxint n
      simp at this
  have hnmlt : (n : ℝ) * x < n := by nlinarith
  have hk_le_n : k ≤ n - 1 := by
    have hklt : (k : ℝ) < n := lt_of_le_of_lt hk_le hnmlt
    have : k < n := by exact_mod_cast hklt
    omega
  have hk_strict : (k : ℝ) < (n : ℝ) * x := by
    rcases lt_or_eq_of_le hk_le with h | h
    · exact h
    · exfalso
      exact hxint k h.symm
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    norm_num
  have hlow : ((n - 1 - k : ℕ) : ℝ) ≤ (n : ℝ) * (1 - x) := by
    rw [Nat.cast_sub (by omega : k ≤ n - 1)]
    change ((n - 1 : ℕ) : ℝ) - (k : ℝ) ≤ (n : ℝ) * (1 - x)
    rw [hn1]
    nlinarith
  have hhigh : (n : ℝ) * (1 - x) < ((n - 1 - k : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : k ≤ n - 1)]
    change (n : ℝ) * (1 - x) < ((n - 1 : ℕ) : ℝ) - (k : ℝ) + 1
    rw [hn1]
    nlinarith
  exact (Nat.floor_eq_iff (by nlinarith : 0 ≤ (n : ℝ) * (1 - x))).mpr ⟨hlow, hhigh⟩

private lemma floorFin_symm_of_not_int {n : ℕ} (hn : 0 < n) {x : I}
    (hx : ∀ m : ℕ, (n : ℝ) * (x : ℝ) ≠ m) :
    (floorFin n hn (unitInterval.symm x) : ℕ) = n - 1 - (floorFin n hn x : ℕ) := by
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hxlt : (x : ℝ) < 1 := by
    rcases lt_or_eq_of_le hx1 with h | h
    · exact h
    · exfalso
      apply hx n
      rw [h]
      simp
  have hnxint : ∀ m : ℕ, (n : ℝ) * (1 - (x : ℝ)) ≠ m := by
    intro m hm
    have hnx0 : 0 ≤ (n : ℝ) * (x : ℝ) := mul_nonneg (Nat.cast_nonneg n) hx0
    have hnxlt : (n : ℝ) * (x : ℝ) < n := by
      nlinarith [hxlt, hnpos]
    -- `(n : ℝ) * (1 - x) = m` implies `n * x = n - m`
    have hm_le : (m : ℝ) ≤ (n : ℝ) := by
      rw [← hm]
      nlinarith [hx0, hnpos]
    have hmn : m ≤ n := by exact_mod_cast hm_le
    apply hx (n - m)
    have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub hmn]
    rw [hcast]
    linarith
  have hsymm_val : ((unitInterval.symm x : I) : ℝ) = 1 - (x : ℝ) := rfl
  have hlt : ((unitInterval.symm x : I) : ℝ) < 1 := by
    rw [hsymm_val]
    have : 0 < (x : ℝ) := by
      rcases lt_or_eq_of_le hx0 with h | h
      · exact h
      · exfalso
        apply hx 0
        rw [← h]
        simp
    linarith
  rw [floorFin_val_of_lt_one hn hlt, floorFin_val_of_lt_one hn hxlt]
  rw [hsymm_val]
  exact floor_mul_one_sub hn hx0 hx1 hx

private noncomputable def wordPairCost (r ε : ℝ) (b : Fin 2) (m : ℕ) (h : ℝ) : ℝ :=
  (if b = 0 then distCost h (m : ℝ)
   else if ε < ((m : ℝ) - 1) / r then distCost h (m : ℝ) else 0) / r

private lemma wordPairCost_symm (r ε : ℝ) (b : Fin 2) (m : ℕ) (h : ℝ) :
    wordPairCost r ε b m ((m : ℝ) - h) = wordPairCost r ε b m h := by
  have hdist : distCost ((m : ℝ) - h) (m : ℝ) = distCost h (m : ℝ) := by
    unfold distCost
    rw [show (m : ℝ) - ((m : ℝ) - h) = h by ring, min_comm]
  unfold wordPairCost
  by_cases hb : b = 0
  · simp [hb, hdist]
  · split_ifs <;> simp [hdist]

private lemma wordCode_zero_eq_costSum (n : ℕ) (r ε : ℝ) (k : ℕ → ℕ) (z : I × I) :
    wordCode n r k 0 z =
      ∑ i ∈ Finset.range n,
        wordPairCost r ε 0 (k i)
          (residualGap k ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊ ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊ i) := by
  classical
  set S : ℕ := ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊
  set T : ℕ := ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊
  have hST : S ≤ T := Nat.floor_mono (mul_le_mul_of_nonneg_left min_le_max (Nat.cast_nonneg n))
  have hTn : T ≤ n := by
    dsimp [T]
    exact floor_mul_le_nat n (max z.1 z.2)
  have hsum := wordLoopDist_eq_sum_range_of_le (k := k) hST hTn
  rw [show wordCode n r k 0 z = wordLoopDist k S T / r by simp [wordCode, S, T]]
  rw [hsum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp [wordPairCost, distCost]

private lemma wordLargeDist_eq_costSum (n : ℕ) (r ε : ℝ) (k : ℕ → ℕ) (z : I × I) :
    wordLargeDist n r ε k z =
      ∑ i ∈ Finset.range n,
        wordPairCost r ε 1 (k i)
          (residualGap k ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊ ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊ i) := by
  rw [wordLargeDist, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  simp [wordPairCost, show (1 : Fin 2) ≠ 0 by decide]

private noncomputable def gridCost (n : ℕ) (r ε : ℝ) (k : ℕ → ℕ) {q : ℕ}
    (s : Fin q → Fin n × Fin n) (b : Fin 2) (i : Fin q) : ℝ :=
  ∑ j ∈ Finset.range n,
    wordPairCost r ε b (k j)
      (residualGap k (max (s i).1.val (s i).2.val) (min (s i).1.val (s i).2.val) j)

private noncomputable def wordObsAtGrid (n : ℕ) (hn : 0 < n) (r ε : ℝ) (k : ℕ → ℕ) {q : ℕ}
    (s : Fin q → Fin n × Fin n) : Fin 2 → Fin q → ℝ :=
  fun b i =>
    if b = 0 then wordCode n r k 0 (finLo n hn (s i).1, finLo n hn (s i).2)
    else wordLargeDist n r ε k (finLo n hn (s i).1, finLo n hn (s i).2)

private lemma wordObsAtGrid_eq_gridCost (n : ℕ) (hn : 0 < n) (r ε : ℝ) (k : ℕ → ℕ)
    {q : ℕ} (s : Fin q → Fin n × Fin n) :
    wordObsAtGrid n hn r ε k s = gridCost n r ε k s := by
  funext b i
  have hmin : ⌊(n : ℝ) * (min (finLo n hn (s i).1 : I) (finLo n hn (s i).2 : I) : I)⌋₊ =
      min (s i).1.val (s i).2.val := by
    rw [floor_mul_min_nat, floor_finLo, floor_finLo]
  have hmax : ⌊(n : ℝ) * (max (finLo n hn (s i).1 : I) (finLo n hn (s i).2 : I) : I)⌋₊ =
      max (s i).1.val (s i).2.val := by
    rw [floor_mul_max_nat, floor_finLo, floor_finLo]
  rw [wordObsAtGrid, gridCost]
  by_cases hb : b = 0
  · subst b
    simp only [ite_true]
    rw [wordCode_zero_eq_costSum (ε := ε)]
    rw [hmin, hmax]
    apply Finset.sum_congr rfl
    intro j hj
    rw [residualGap_comm]
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst hb1
    simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false]
    rw [wordLargeDist_eq_costSum]
    rw [hmin, hmax]
    apply Finset.sum_congr rfl
    intro j hj
    rw [residualGap_comm]

private noncomputable def revGrid (n : ℕ) (hn : 0 < n) {q : ℕ}
    (s : Fin q → Fin n × Fin n) : Fin q → Fin n × Fin n :=
  fun i => (revFin n hn (s i).1, revFin n hn (s i).2)

private lemma gridCost_revGrid (n : ℕ) (hn : 0 < n) (r ε : ℝ) (k : ℕ → ℕ) {q : ℕ}
    (s : Fin q → Fin n × Fin n) (b : Fin 2) (i : Fin q) :
    gridCost n r ε k (revGrid n hn s) b i =
      ∑ j ∈ Finset.range n,
        wordPairCost r ε b (k j)
          (residualGap k (n - 1 - max (s i).1.val (s i).2.val)
            (n - 1 - min (s i).1.val (s i).2.val) j) := by
  rw [gridCost]
  apply Finset.sum_congr rfl
  intro j hj
  have h1 : max (revFin n hn (s i).1).val (revFin n hn (s i).2).val =
      n - 1 - min (s i).1.val (s i).2.val := by
    rw [revFin_val, revFin_val]
    omega
  have h2 : min (revFin n hn (s i).1).val (revFin n hn (s i).2).val =
      n - 1 - max (s i).1.val (s i).2.val := by
    rw [revFin_val, revFin_val]
    omega
  rw [revGrid, h1, h2, residualGap_comm]

private lemma rotatedWord_gridCost_reflect_fixed_x {n : ℕ} (hn : 0 < n) {r ε : ℝ} {q : ℕ}
    (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n) (s : Fin q → Fin n × Fin n) :
    (uniformOn (univ : Set (Equiv.Perm (Fin n)))).map
      (fun p b i => gridCost n r ε (rotatedWord minIndex (x, p)) (revGrid n hn s) b i) =
    (uniformOn (univ : Set (Equiv.Perm (Fin n)))).map
      (fun p b i => gridCost n r ε (rotatedWord minIndex (x, p)) s b i) := by
  classical
  let U := uniformOn (univ : Set (Equiv.Perm (Fin n)))
  let sNat : Fin q → ℕ := fun i => max (s i).1.val (s i).2.val
  let tNat : Fin q → ℕ := fun i => min (s i).1.val (s i).2.val
  have hs : ∀ j, sNat j < n := by
    intro j
    have h1 := (s j).1.isLt
    have h2 := (s j).2.isLt
    simp only [sNat]
    omega
  have ht : ∀ j, tNat j < n := by
    intro j
    have h1 := (s j).1.isLt
    have h2 := (s j).2.isLt
    simp only [tNat]
    omega
  have hmain := map_rotatedWord_costs_reflect x hx (wordPairCost r ε) (wordPairCost_symm r ε)
    sNat tNat hs ht
  -- rewrite both sides to the desired gridCost expressions
  calc
    U.map (fun p b i => gridCost n r ε (rotatedWord minIndex (x, p)) (revGrid n hn s) b i)
        = U.map (fun p (b : Fin 2) (i : Fin q) =>
            ∑ j ∈ Finset.range n,
              wordPairCost r ε b (rotatedWord minIndex (x, p) j)
                (residualGap (rotatedWord minIndex (x, p))
                  (n - 1 - sNat i) (n - 1 - tNat i) j)) := by
          congr 1
          funext p b i
          exact gridCost_revGrid n hn r ε (rotatedWord minIndex (x, p)) s b i
    _ = U.map (fun p (b : Fin 2) (i : Fin q) =>
            ∑ j ∈ Finset.range n,
              wordPairCost r ε b (rotatedWord minIndex (x, p) j)
                (residualGap (rotatedWord minIndex (x, p)) (sNat i) (tNat i) j)) := hmain
    _ = U.map (fun p b i => gridCost n r ε (rotatedWord minIndex (x, p)) s b i) := by
          rfl

private lemma map_prod_of_ae_map_eq
    {X P A : Type*}
    [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace A]
    [TopologicalSpace A] [BorelSpace A] [HasOuterApproxClosed A]
    (ν : Measure X) [IsProbabilityMeasure ν]
    (U : Measure P) [IsProbabilityMeasure U]
    {f h : X → P → A}
    (hf : Measurable (fun z : X × P => f z.1 z.2))
    (hh : Measurable (fun z : X × P => h z.1 z.2))
    (hae : ∀ᵐ x ∂ν, U.map (f x) = U.map (h x)) :
    (ν.prod U).map (fun z => f z.1 z.2) = (ν.prod U).map (fun z => h z.1 z.2) := by
  classical
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hF_cont : Continuous F := F.continuous
  have hF_bdd : ∀ a : A, ‖F a‖ ≤ ‖F‖ := fun a => F.norm_coe_le_norm a
  have hGf_meas : Measurable (fun z : X × P => F (f z.1 z.2)) :=
    F.continuous.measurable.comp hf
  have hGh_meas : Measurable (fun z : X × P => F (h z.1 z.2)) :=
    F.continuous.measurable.comp hh
  have hGf_int : Integrable (fun z : X × P => F (f z.1 z.2)) (ν.prod U) :=
    Integrable.of_bound hGf_meas.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun z => hF_bdd _)
  have hGh_int : Integrable (fun z : X × P => F (h z.1 z.2)) (ν.prod U) :=
    Integrable.of_bound hGh_meas.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun z => hF_bdd _)
  rw [integral_map hf.aemeasurable hF_cont.measurable.aestronglyMeasurable,
    integral_map hh.aemeasurable hF_cont.measurable.aestronglyMeasurable]
  rw [integral_prod _ hGf_int, integral_prod _ hGh_int]
  apply integral_congr_ae
  filter_upwards [hae] with x hx
  have hprod : Measurable (fun p : P => (x, p)) := measurable_const.prodMk measurable_id
  have hfx_meas : Measurable (fun p : P => f x p) := hf.comp hprod
  have hhx_meas : Measurable (fun p : P => h x p) := hh.comp hprod
  calc
    ∫ p, F (f x p) ∂U = ∫ a, F a ∂(U.map (fun p => f x p)) :=
      (integral_map hfx_meas.aemeasurable hF_cont.measurable.aestronglyMeasurable).symm
    _ = ∫ a, F a ∂(U.map (fun p => h x p)) := by rw [hx]
    _ = ∫ p, F (h x p) ∂U :=
      integral_map hhx_meas.aemeasurable hF_cont.measurable.aestronglyMeasurable

private lemma prod_map_fiber_eq
    {Ω Z S A : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Z] [MeasurableSpace S] [MeasurableSpace A]
    [TopologicalSpace Z] [BorelSpace Z] [TopologicalSpace A] [BorelSpace A]
    [BorelSpace (Z × A)] [HasOuterApproxClosed (Z × A)]
    [Countable S] [MeasurableSingletonClass S]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure Z) [IsProbabilityMeasure ν]
    (g : Z → S) (hg : Measurable g)
    {f h : S → Ω → A}
    (hf : ∀ s, Measurable (fun ω => f s ω))
    (hh : ∀ s, Measurable (fun ω => h s ω))
    (heq : ∀ s, μ.map (f s) = μ.map (h s)) :
    (μ.prod ν).map (fun x => (x.2, f (g x.2) x.1)) =
    (μ.prod ν).map (fun x => (x.2, h (g x.2) x.1)) := by
  classical
  apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hF_cont : Continuous F := F.continuous
  have hF_bdd : ∀ a : Z × A, ‖F a‖ ≤ ‖F‖ := fun a => F.norm_coe_le_norm a
  have hfj : Measurable (fun p : Ω × S => f p.2 p.1) :=
    measurable_from_prod_countable_left (f := fun p : Ω × S => f p.2 p.1) (fun s => hf s)
  have hhj : Measurable (fun p : Ω × S => h p.2 p.1) :=
    measurable_from_prod_countable_left (f := fun p : Ω × S => h p.2 p.1) (fun s => hh s)
  have hmaps : Measurable (fun x : Ω × Z => (x.1, g x.2)) :=
    measurable_fst.prodMk (hg.comp measurable_snd)
  have hfjoint : Measurable (fun x : Ω × Z => f (g x.2) x.1) := hfj.comp hmaps
  have hhjoint : Measurable (fun x : Ω × Z => h (g x.2) x.1) := hhj.comp hmaps
  have hmapf : Measurable (fun x : Ω × Z => (x.2, f (g x.2) x.1)) :=
    measurable_snd.prodMk hfjoint
  have hmaph : Measurable (fun x : Ω × Z => (x.2, h (g x.2) x.1)) :=
    measurable_snd.prodMk hhjoint
  have hFf_meas : Measurable (fun x : Ω × Z => F (x.2, f (g x.2) x.1)) :=
    F.continuous.measurable.comp hmapf
  have hFh_meas : Measurable (fun x : Ω × Z => F (x.2, h (g x.2) x.1)) :=
    F.continuous.measurable.comp hmaph
  have hFf_int : Integrable (fun x : Ω × Z => F (x.2, f (g x.2) x.1)) (μ.prod ν) :=
    Integrable.of_bound hFf_meas.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun x => hF_bdd _)
  have hFh_int : Integrable (fun x : Ω × Z => F (x.2, h (g x.2) x.1)) (μ.prod ν) :=
    Integrable.of_bound hFh_meas.aestronglyMeasurable ‖F‖
      (Filter.Eventually.of_forall fun x => hF_bdd _)
  rw [integral_map hmapf.aemeasurable hF_cont.measurable.aestronglyMeasurable,
    integral_map hmaph.aemeasurable hF_cont.measurable.aestronglyMeasurable]
  rw [integral_prod_symm _ hFf_int, integral_prod_symm _ hFh_int]
  apply integral_congr_ae (Filter.Eventually.of_forall _)
  intro T
  let G : A → ℝ := fun a => F (T, a)
  have hGcont : Continuous G :=
    hF_cont.comp (continuous_const.prodMk continuous_id)
  have hGmeas : Measurable G := hGcont.measurable
  have hfT : Measurable (fun ω : Ω => f (g T) ω) := hf (g T)
  have hhT : Measurable (fun ω : Ω => h (g T) ω) := hh (g T)
  calc
    ∫ ω, F (T, f (g T) ω) ∂μ
        = ∫ a, G a ∂(μ.map (fun ω => f (g T) ω)) :=
          (integral_map hfT.aemeasurable hGmeas.aestronglyMeasurable).symm
    _ = ∫ a, G a ∂(μ.map (fun ω => h (g T) ω)) := by rw [heq (g T)]
    _ = ∫ ω, F (T, h (g T) ω) ∂μ :=
          integral_map hhT.aemeasurable hGmeas.aestronglyMeasurable

private lemma arrangedLaw_gridCost_reflect {n : ℕ} (hn : 0 < n) {r ε : ℝ} {q : ℕ}
    (ν : Measure (Fin n → ℕ)) [IsProbabilityMeasure ν]
    (hsum : ∀ᵐ x ∂ν, ∑ i, x i + 1 = n) (s : Fin q → Fin n × Fin n) :
    (arrangedLaw ν).map (fun ω b i =>
      gridCost n r ε (rotatedWord minIndex ω) (revGrid n hn s) b i) =
    (arrangedLaw ν).map (fun ω b i =>
      gridCost n r ε (rotatedWord minIndex ω) s b i) := by
  classical
  rw [arrangedLaw]
  refine map_prod_of_ae_map_eq (ν := ν)
    (U := uniformOn (univ : Set (Equiv.Perm (Fin n))))
    (f := fun x p b i => gridCost n r ε (rotatedWord minIndex (x, p)) (revGrid n hn s) b i)
    (h := fun x p b i => gridCost n r ε (rotatedWord minIndex (x, p)) s b i) ?_ ?_ ?_
  · exact measurable_of_countable _
  · exact measurable_of_countable _
  · filter_upwards [hsum] with x hx
    exact rotatedWord_gridCost_reflect_fixed_x hn x hx s


private noncomputable abbrev timeLaw (q : ℕ) : Measure (Fin q → I × I) :=
  Measure.pi fun _ : Fin q => (volume : Measure (I × I))

private instance reflectedTimesTimeLawProbability (q : ℕ) : IsProbabilityMeasure (timeLaw q) := by
  unfold timeLaw
  infer_instance

private abbrev timeSymm (q : ℕ) : (Fin q → I × I) → (Fin q → I × I) :=
  fun T i => (unitInterval.symm (T i).1, unitInterval.symm (T i).2)

private lemma measurePreserving_timeSymm (q : ℕ) :
    MeasurePreserving (timeSymm q) (timeLaw q) (timeLaw q) := by
  have hpair : MeasurePreserving (fun z : I × I => (unitInterval.symm z.1, unitInterval.symm z.2))
      (volume : Measure (I × I)) (volume : Measure (I × I)) := by
    exact (unitInterval.measurePreserving_symm).prod (unitInterval.measurePreserving_symm)
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin q => (volume : Measure (I × I)))
    (f := fun _ : Fin q => fun z : I × I => (unitInterval.symm z.1, unitInterval.symm z.2))
    (fun _ => hpair.measurable.aemeasurable)
  refine ⟨?_, ?_⟩
  · exact measurable_pi_iff.mpr fun i =>
      hpair.measurable.comp (measurable_pi_apply i)
  · rw [hpair.map_eq] at hpi
    exact hpi

private def goodTimeCoord (n : ℕ) (x : I) : Prop :=
  ∀ m : ℕ, (n : ℝ) * (x : ℝ) ≠ (m : ℝ)

private def goodTime (n : ℕ) {q : ℕ} (T : Fin q → I × I) : Prop :=
  ∀ i : Fin q, goodTimeCoord n (T i).1 ∧ goodTimeCoord n (T i).2

private lemma goodTimeCoord_lt_one {n : ℕ} (_hn : 0 < n) {x : I} (hx : goodTimeCoord n x) :
    (x : ℝ) < 1 := by
  rcases lt_or_eq_of_le x.2.2 with h | h
  · exact h
  · exfalso
    apply hx n
    rw [h]
    simp

private lemma goodTimeCoord_pos {n : ℕ} (_hn : 0 < n) {x : I} (hx : goodTimeCoord n x) :
    0 < (x : ℝ) := by
  rcases lt_or_eq_of_le x.2.1 with h | h
  · exact h
  · exfalso
    apply hx 0
    rw [← h]
    simp

private lemma goodTimeCoord_floor_symm {n : ℕ} (hn : 0 < n) {x : I} (hx : goodTimeCoord n x) :
    ⌊(n : ℝ) * ((unitInterval.symm x : I) : ℝ)⌋₊ = n - 1 - ⌊(n : ℝ) * (x : ℝ)⌋₊ := by
  have hsymm : ((unitInterval.symm x : I) : ℝ) = 1 - (x : ℝ) := rfl
  rw [hsymm]
  exact floor_mul_one_sub hn x.2.1 x.2.2 hx

private lemma goodTimeCoord_symm {n : ℕ} (hn : 0 < n) {x : I} (hx : goodTimeCoord n x) :
    goodTimeCoord n (unitInterval.symm x) := by
  intro m hm
  have hx0 : 0 ≤ (x : ℝ) := x.2.1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsymm : ((unitInterval.symm x : I) : ℝ) = 1 - (x : ℝ) := rfl
  rw [hsymm] at hm
  have hm_le : (m : ℝ) ≤ (n : ℝ) := by nlinarith [hx0, hnpos, hm]
  have hmn : m ≤ n := by exact_mod_cast hm_le
  apply hx (n - m)
  have hcast : ((n - m : ℕ) : ℝ) = (n : ℝ) - (m : ℝ) := by
    rw [Nat.cast_sub hmn]
  rw [hcast]
  linarith

private lemma goodTimeCoord_bad_finite (n : ℕ) (hn : 0 < n) :
    {x : I | ∃ m : ℕ, (n : ℝ) * (x : ℝ) = (m : ℝ)}.Finite := by
  classical
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  let f : Fin (n + 1) → I := fun m =>
    ⟨(m : ℝ) / n, by
      have hle : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_lt_succ m.isLt)
      exact unitInterval.div_mem (by positivity) hnpos.le hle⟩
  refine (Set.finite_range f).subset ?_
  rintro x ⟨m, hm⟩
  have hx1 : (x : ℝ) ≤ 1 := x.2.2
  have hm_le_n : m ≤ n := by
    have hm0 : (m : ℝ) = (n : ℝ) * (x : ℝ) := hm.symm
    have : (m : ℝ) ≤ (n : ℝ) := by nlinarith [hx1, hnpos, hm0]
    exact_mod_cast this
  refine ⟨⟨m, Nat.lt_succ_of_le hm_le_n⟩, ?_⟩
  apply Subtype.ext
  change (m : ℝ) / n = (x : ℝ)
  field_simp [hnpos.ne']
  linarith [hm]

private lemma goodTimeCoord_bad_volume_zero {n : ℕ} (hn : 0 < n) :
    (volume : Measure I) {x : I | ∃ m : ℕ, (n : ℝ) * (x : ℝ) = (m : ℝ)} = 0 :=
  (goodTimeCoord_bad_finite n hn).measure_zero volume

private lemma goodTimeCoord_bad_volume_zero_prod {n : ℕ} (hn : 0 < n) :
    (volume : Measure (I × I))
      {z : I × I | (∃ m : ℕ, (n : ℝ) * (z.1 : ℝ) = (m : ℝ)) ∨
        (∃ m : ℕ, (n : ℝ) * (z.2 : ℝ) = (m : ℝ))} = 0 := by
  classical
  have hfin : {x : I | ∃ m : ℕ, (n : ℝ) * (x : ℝ) = (m : ℝ)}.Finite :=
    goodTimeCoord_bad_finite n hn
  have hfst : MeasurePreserving (fun z : I × I => z.1) (volume : Measure (I × I)) (volume : Measure I) := by
    simpa only [Measure.volume_eq_prod I I] using
      measurePreserving_fst (μ := (volume : Measure I)) (ν := (volume : Measure I))
  have hsnd : MeasurePreserving (fun z : I × I => z.2) (volume : Measure (I × I)) (volume : Measure I) := by
    simpa only [Measure.volume_eq_prod I I] using
      measurePreserving_snd (μ := (volume : Measure I)) (ν := (volume : Measure I))
  have h1 : (volume : Measure (I × I))
      {z : I × I | ∃ m : ℕ, (n : ℝ) * (z.1 : ℝ) = (m : ℝ)} = 0 := by
    have hset : {z : I × I | ∃ m : ℕ, (n : ℝ) * (z.1 : ℝ) = (m : ℝ)} =
        (fun z : I × I => z.1) ⁻¹' {x : I | ∃ m : ℕ, (n : ℝ) * (x : ℝ) = (m : ℝ)} := rfl
    rw [hset, ← Measure.map_apply hfst.measurable hfin.measurableSet, hfst.map_eq]
    exact goodTimeCoord_bad_volume_zero hn
  have h2 : (volume : Measure (I × I))
      {z : I × I | ∃ m : ℕ, (n : ℝ) * (z.2 : ℝ) = (m : ℝ)} = 0 := by
    have hset : {z : I × I | ∃ m : ℕ, (n : ℝ) * (z.2 : ℝ) = (m : ℝ)} =
        (fun z : I × I => z.2) ⁻¹' {x : I | ∃ m : ℕ, (n : ℝ) * (x : ℝ) = (m : ℝ)} := rfl
    rw [hset, ← Measure.map_apply hsnd.measurable hfin.measurableSet, hsnd.map_eq]
    exact goodTimeCoord_bad_volume_zero hn
  have hset : {z : I × I | (∃ m : ℕ, (n : ℝ) * (z.1 : ℝ) = (m : ℝ)) ∨
        (∃ m : ℕ, (n : ℝ) * (z.2 : ℝ) = (m : ℝ))} =
      {z : I × I | ∃ m : ℕ, (n : ℝ) * (z.1 : ℝ) = (m : ℝ)} ∪
        {z : I × I | ∃ m : ℕ, (n : ℝ) * (z.2 : ℝ) = (m : ℝ)} := rfl
  rw [hset]
  exact measure_union_null h1 h2

private lemma timeLaw_goodTime_ae {n : ℕ} (hn : 0 < n) {q : ℕ} :
    ∀ᵐ T ∂timeLaw q, goodTime n T := by
  classical
  rw [ae_iff]
  let badI : Set I := {x : I | ∃ m : ℕ, (n : ℝ) * (x : ℝ) = (m : ℝ)}
  let B : Set (I × I) := {z : I × I |
    (∃ m : ℕ, (n : ℝ) * (z.1 : ℝ) = (m : ℝ)) ∨
      (∃ m : ℕ, (n : ℝ) * (z.2 : ℝ) = (m : ℝ))}
  have hfin : badI.Finite := goodTimeCoord_bad_finite n hn
  have hBmeas : MeasurableSet B := by
    have hset : B = (fun z : I × I => z.1) ⁻¹' badI ∪ (fun z : I × I => z.2) ⁻¹' badI := rfl
    rw [hset]
    exact (hfin.measurableSet.preimage measurable_fst) |>.union
      (hfin.measurableSet.preimage measurable_snd)
  have hBzero : (volume : Measure (I × I)) B = 0 :=
    goodTimeCoord_bad_volume_zero_prod hn
  have hcoord : ∀ i : Fin q, timeLaw q {T : Fin q → I × I |
      ¬ (goodTimeCoord n (T i).1 ∧ goodTimeCoord n (T i).2)} = 0 := by
    intro i
    have hmp : MeasurePreserving (fun T : Fin q → I × I => T i) (timeLaw q)
        (volume : Measure (I × I)) :=
      measurePreserving_eval (μ := fun _ : Fin q => (volume : Measure (I × I))) i
    have hmeas : MeasurableSet {T : Fin q → I × I | T i ∈ B} :=
      (measurable_pi_apply i) hBmeas
    have hpre : {T : Fin q → I × I | ¬ (goodTimeCoord n (T i).1 ∧ goodTimeCoord n (T i).2)} =
        {T : Fin q → I × I | T i ∈ B} := by
      ext T
      simp only [Set.mem_ofPred_eq, B, goodTimeCoord, not_and_or, not_forall, not_not]
    rw [hpre]
    calc
      timeLaw q {T : Fin q → I × I | T i ∈ B}
          = (Measure.map (fun T : Fin q → I × I => T i) (timeLaw q)) B :=
            (Measure.map_apply (measurable_pi_apply i) hBmeas).symm
      _ = (volume : Measure (I × I)) B := by rw [hmp.map_eq]
      _ = 0 := hBzero
  have hsub : {T : Fin q → I × I | ¬ goodTime n T} ⊆
      ⋃ i : Fin q, {T : Fin q → I × I |
        ¬ (goodTimeCoord n (T i).1 ∧ goodTimeCoord n (T i).2)} := by
    intro T hT
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    simp only [goodTime] at hT
    exact not_forall.mp hT
  exact measure_mono_null hsub (measure_iUnion_null hcoord)

private lemma floorFin_goodTime_val {n : ℕ} (hn : 0 < n) {x : I} (hx : goodTimeCoord n x) :
    (floorFin n hn x : ℕ) = ⌊(n : ℝ) * (x : ℝ)⌋₊ :=
  floorFin_val_of_lt_one hn (goodTimeCoord_lt_one hn hx)

private lemma wordCode_eq_of_grid_eq (n : ℕ) (r : ℝ) (k : ℕ → ℕ) {z z' : I × I}
    (hmin : ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊ = ⌊(n : ℝ) * (min z'.1 z'.2 : I)⌋₊)
    (hmax : ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊ = ⌊(n : ℝ) * (max z'.1 z'.2 : I)⌋₊) :
    wordCode n r k 0 z = wordCode n r k 0 z' := by
  rw [wordCode_zero_eq_costSum (ε := 0), wordCode_zero_eq_costSum (ε := 0), hmin, hmax]

private lemma wordLargeDist_eq_of_grid_eq (n : ℕ) (r ε : ℝ) (k : ℕ → ℕ) {z z' : I × I}
    (hmin : ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊ = ⌊(n : ℝ) * (min z'.1 z'.2 : I)⌋₊)
    (hmax : ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊ = ⌊(n : ℝ) * (max z'.1 z'.2 : I)⌋₊) :
    wordLargeDist n r ε k z = wordLargeDist n r ε k z' := by
  rw [wordLargeDist_eq_costSum, wordLargeDist_eq_costSum, hmin, hmax]

private lemma wordCode_eq_at_finLo (n : ℕ) (hn : 0 < n) (r : ℝ) (k : ℕ → ℕ) {x y : I}
    (hx : goodTimeCoord n x) (hy : goodTimeCoord n y) :
    wordCode n r k 0 (x, y) =
      wordCode n r k 0 (finLo n hn (floorFin n hn x), finLo n hn (floorFin n hn y)) := by
  apply wordCode_eq_of_grid_eq n r k
  · rw [floor_mul_min_nat, floor_mul_min_nat, floor_finLo, floor_finLo,
      floorFin_goodTime_val hn hx, floorFin_goodTime_val hn hy]
  · rw [floor_mul_max_nat, floor_mul_max_nat, floor_finLo, floor_finLo,
      floorFin_goodTime_val hn hx, floorFin_goodTime_val hn hy]

private lemma wordLargeDist_eq_at_finLo (n : ℕ) (hn : 0 < n) (r ε : ℝ) (k : ℕ → ℕ) {x y : I}
    (hx : goodTimeCoord n x) (hy : goodTimeCoord n y) :
    wordLargeDist n r ε k (x, y) =
      wordLargeDist n r ε k (finLo n hn (floorFin n hn x), finLo n hn (floorFin n hn y)) := by
  apply wordLargeDist_eq_of_grid_eq n r ε k
  · rw [floor_mul_min_nat, floor_mul_min_nat, floor_finLo, floor_finLo,
      floorFin_goodTime_val hn hx, floorFin_goodTime_val hn hy]
  · rw [floor_mul_max_nat, floor_mul_max_nat, floor_finLo, floor_finLo,
      floorFin_goodTime_val hn hx, floorFin_goodTime_val hn hy]

private lemma wordCode_symm_eq_at_revLo (n : ℕ) (hn : 0 < n) (r : ℝ) (k : ℕ → ℕ) {x y : I}
    (hx : goodTimeCoord n x) (hy : goodTimeCoord n y) :
    wordCode n r k 0 (unitInterval.symm x, unitInterval.symm y) =
      wordCode n r k 0 (finLo n hn (revFin n hn (floorFin n hn x)),
        finLo n hn (revFin n hn (floorFin n hn y))) := by
  apply wordCode_eq_of_grid_eq n r k
  · rw [floor_mul_min_nat, floor_mul_min_nat, floor_finLo, floor_finLo,
      goodTimeCoord_floor_symm hn hx, goodTimeCoord_floor_symm hn hy,
      revFin_val, revFin_val, floorFin_goodTime_val hn hx, floorFin_goodTime_val hn hy]
  · rw [floor_mul_max_nat, floor_mul_max_nat, floor_finLo, floor_finLo,
      goodTimeCoord_floor_symm hn hx, goodTimeCoord_floor_symm hn hy,
      revFin_val, revFin_val, floorFin_goodTime_val hn hx, floorFin_goodTime_val hn hy]

private lemma wordLargeDist_symm_eq_at_revLo (n : ℕ) (hn : 0 < n) (r ε : ℝ) (k : ℕ → ℕ)
    {x y : I} (hx : goodTimeCoord n x) (hy : goodTimeCoord n y) :
    wordLargeDist n r ε k (unitInterval.symm x, unitInterval.symm y) =
      wordLargeDist n r ε k (finLo n hn (revFin n hn (floorFin n hn x)),
        finLo n hn (revFin n hn (floorFin n hn y))) := by
  apply wordLargeDist_eq_of_grid_eq n r ε k
  · rw [floor_mul_min_nat, floor_mul_min_nat, floor_finLo, floor_finLo,
      goodTimeCoord_floor_symm hn hx, goodTimeCoord_floor_symm hn hy,
      revFin_val, revFin_val, floorFin_goodTime_val hn hx, floorFin_goodTime_val hn hy]
  · rw [floor_mul_max_nat, floor_mul_max_nat, floor_finLo, floor_finLo,
      goodTimeCoord_floor_symm hn hx, goodTimeCoord_floor_symm hn hy,
      revFin_val, revFin_val, floorFin_goodTime_val hn hx, floorFin_goodTime_val hn hy]

private def gridMap (n : ℕ) (hn : 0 < n) {q : ℕ} (T : Fin q → I × I) : Fin q → Fin n × Fin n :=
  fun i => (floorFin n hn (T i).1, floorFin n hn (T i).2)

private lemma measurable_gridMap (n : ℕ) (hn : 0 < n) (q : ℕ) :
    Measurable (gridMap n hn (q := q)) := by
  rw [measurable_pi_iff]
  intro i
  have hfst : Measurable (fun T : Fin q → I × I => T i) := measurable_pi_apply i
  exact ((measurable_floorFin n hn).comp (measurable_fst.comp hfst)).prodMk
    ((measurable_floorFin n hn).comp (measurable_snd.comp hfst))

private noncomputable abbrev codeLargeAt {q : ℕ} (n : ℕ) (r ε : ℝ) (k : ℕ → ℕ)
    (T : Fin q → I × I) : (Fin q → ℝ) × (Fin q → ℝ) :=
  ((fun i => wordCode n r k 0 (T i)), (fun i => wordLargeDist n r ε k (T i)))

private abbrev assembleCost {q : ℕ} (arr : Fin 2 → Fin q → ℝ) : (Fin q → ℝ) × (Fin q → ℝ) :=
  (fun i => arr 0 i, fun i => arr 1 i)

private lemma measurable_assembleCost (q : ℕ) :
    Measurable (assembleCost (q := q)) := by
  have h0 : Measurable (fun arr : Fin 2 → Fin q → ℝ => fun i : Fin q => arr 0 i) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).comp (measurable_pi_apply 0)
  have h1 : Measurable (fun arr : Fin 2 → Fin q → ℝ => fun i : Fin q => arr 1 i) :=
    measurable_pi_iff.mpr fun i => (measurable_pi_apply i).comp (measurable_pi_apply 1)
  exact h0.prodMk h1

private lemma codeLargeAt_ae_eq_gridCost {n : ℕ} (hn : 0 < n) {r ε : ℝ} {q : ℕ} :
    ∀ᵐ T ∂timeLaw q, ∀ k : ℕ → ℕ,
      codeLargeAt (q := q) n r ε k T =
        assembleCost (gridCost n r ε k (gridMap n hn T)) := by
  filter_upwards [timeLaw_goodTime_ae (n := n) hn (q := q)] with T hT k
  apply Prod.ext
  · funext i
    have h0 := congrFun (congrFun (wordObsAtGrid_eq_gridCost n hn r ε k (gridMap n hn T)) 0) i
    calc
      wordCode n r k 0 (T i)
          = wordCode n r k 0 (finLo n hn (floorFin n hn (T i).1),
              finLo n hn (floorFin n hn (T i).2)) :=
            wordCode_eq_at_finLo n hn r k (hT i).1 (hT i).2
      _ = wordObsAtGrid n hn r ε k (gridMap n hn T) 0 i := rfl
      _ = gridCost n r ε k (gridMap n hn T) 0 i := h0
  · funext i
    have h1 := congrFun (congrFun (wordObsAtGrid_eq_gridCost n hn r ε k (gridMap n hn T)) 1) i
    calc
      wordLargeDist n r ε k (T i)
          = wordLargeDist n r ε k (finLo n hn (floorFin n hn (T i).1),
              finLo n hn (floorFin n hn (T i).2)) :=
            wordLargeDist_eq_at_finLo n hn r ε k (hT i).1 (hT i).2
      _ = wordObsAtGrid n hn r ε k (gridMap n hn T) 1 i := by
            simp [wordObsAtGrid, gridMap]
      _ = gridCost n r ε k (gridMap n hn T) 1 i := h1

private lemma codeLargeAtSymm_ae_eq_gridCost {n : ℕ} (hn : 0 < n) {r ε : ℝ} {q : ℕ} :
    ∀ᵐ T ∂timeLaw q, ∀ k : ℕ → ℕ,
      codeLargeAt (q := q) n r ε k (timeSymm q T) =
        assembleCost (gridCost n r ε k (revGrid n hn (gridMap n hn T))) := by
  filter_upwards [timeLaw_goodTime_ae (n := n) hn (q := q)] with T hT k
  apply Prod.ext
  · funext i
    have h0 := congrFun (congrFun
      (wordObsAtGrid_eq_gridCost n hn r ε k (revGrid n hn (gridMap n hn T))) 0) i
    calc
      wordCode n r k 0 (timeSymm q T i)
          = wordCode n r k 0 (finLo n hn (revFin n hn (floorFin n hn (T i).1)),
              finLo n hn (revFin n hn (floorFin n hn (T i).2))) :=
            wordCode_symm_eq_at_revLo n hn r k (hT i).1 (hT i).2
      _ = wordObsAtGrid n hn r ε k (revGrid n hn (gridMap n hn T)) 0 i := by
            simp [wordObsAtGrid, revGrid, gridMap]
      _ = gridCost n r ε k (revGrid n hn (gridMap n hn T)) 0 i := h0
  · funext i
    have h1 := congrFun (congrFun
      (wordObsAtGrid_eq_gridCost n hn r ε k (revGrid n hn (gridMap n hn T))) 1) i
    calc
      wordLargeDist n r ε k (timeSymm q T i)
          = wordLargeDist n r ε k (finLo n hn (revFin n hn (floorFin n hn (T i).1)),
              finLo n hn (revFin n hn (floorFin n hn (T i).2))) :=
            wordLargeDist_symm_eq_at_revLo n hn r ε k (hT i).1 (hT i).2
      _ = wordObsAtGrid n hn r ε k (revGrid n hn (gridMap n hn T)) 1 i := by
            simp [wordObsAtGrid, revGrid, gridMap]
      _ = gridCost n r ε k (revGrid n hn (gridMap n hn T)) 1 i := h1

private lemma arrangedLaw_codeLarge_reflect {n : ℕ} (hn : 0 < n) {r ε : ℝ} {q : ℕ}
    (ν : Measure (Fin n → ℕ)) [IsProbabilityMeasure ν]
    (hsum : ∀ᵐ x ∂ν, ∑ i, x i + 1 = n) :
    ((arrangedLaw ν).prod (timeLaw q)).map
      (fun w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (Fin q → I × I) =>
        (w.2, codeLargeAt (q := q) n r ε (rotatedWord minIndex w.1) (timeSymm q w.2))) =
    ((arrangedLaw ν).prod (timeLaw q)).map
      (fun w : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (Fin q → I × I) =>
        (w.2, codeLargeAt (q := q) n r ε (rotatedWord minIndex w.1) w.2)) := by
  classical
  let μ := arrangedLaw ν
  let Θ := timeLaw q
  let g := gridMap n hn (q := q)
  let f : (Fin q → Fin n × Fin n) → ((Fin n → ℕ) × Equiv.Perm (Fin n)) →
      (Fin q → ℝ) × (Fin q → ℝ) :=
    fun s ω => assembleCost (gridCost n r ε (rotatedWord minIndex ω) s)
  have hgrid : (μ.prod Θ).map (fun x => (x.2, f (revGrid n hn (g x.2)) x.1)) =
      (μ.prod Θ).map (fun x => (x.2, f (g x.2) x.1)) := by
    refine prod_map_fiber_eq (μ := μ) (ν := Θ) (g := g) (measurable_gridMap n hn q)
      (f := fun s ω => f (revGrid n hn s) ω) (h := f) ?_ ?_ ?_
    · intro s
      exact measurable_of_countable _
    · intro s
      exact measurable_of_countable _
    · intro s
      have hcost := arrangedLaw_gridCost_reflect (n := n) hn (r := r) (ε := ε) (q := q)
        (ν := ν) hsum s
      have hmap := congrArg (fun m : Measure (Fin 2 → Fin q → ℝ) => m.map (assembleCost (q := q))) hcost
      have hL : (μ.map (fun ω b i => gridCost n r ε (rotatedWord minIndex ω)
          (revGrid n hn s) b i)).map (assembleCost (q := q)) =
          μ.map (fun ω => f (revGrid n hn s) ω) := by
        rw [Measure.map_map (measurable_assembleCost q) (measurable_of_countable _)]
        rfl
      have hR : (μ.map (fun ω b i => gridCost n r ε (rotatedWord minIndex ω) s b i)).map
          (assembleCost (q := q)) = μ.map (fun ω => f s ω) := by
        rw [Measure.map_map (measurable_assembleCost q) (measurable_of_countable _)]
        rfl
      rwa [hL, hR] at hmap
  have hsnd : ∀ᵐ x ∂(μ.prod Θ), goodTime n x.2 :=
    (measurePreserving_snd (μ := μ) (ν := Θ)).quasiMeasurePreserving.ae
      (timeLaw_goodTime_ae (n := n) hn (q := q))
  have hmapSymm : (μ.prod Θ).map
      (fun x : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (Fin q → I × I) =>
        (x.2, codeLargeAt (q := q) n r ε (rotatedWord minIndex x.1) (timeSymm q x.2))) =
      (μ.prod Θ).map (fun x => (x.2, f (revGrid n hn (g x.2)) x.1)) := by
    apply Measure.map_congr
    filter_upwards [hsnd,
      (measurePreserving_snd (μ := μ) (ν := Θ)).quasiMeasurePreserving.ae
        (codeLargeAtSymm_ae_eq_gridCost (n := n) hn (r := r) (ε := ε) (q := q))] with x _ hcode
    exact congrArg (fun z => (x.2, z)) (hcode (rotatedWord minIndex x.1))
  have hmapOrig : (μ.prod Θ).map
      (fun x : ((Fin n → ℕ) × Equiv.Perm (Fin n)) × (Fin q → I × I) =>
        (x.2, codeLargeAt (q := q) n r ε (rotatedWord minIndex x.1) x.2)) =
      (μ.prod Θ).map (fun x => (x.2, f (g x.2) x.1)) := by
    apply Measure.map_congr
    filter_upwards [hsnd,
      (measurePreserving_snd (μ := μ) (ν := Θ)).quasiMeasurePreserving.ae
        (codeLargeAt_ae_eq_gridCost (n := n) hn (r := r) (ε := ε) (q := q))] with x _ hcode
    exact congrArg (fun z => (x.2, z)) (hcode (rotatedWord minIndex x.1))
  rw [hmapSymm, hgrid, hmapOrig]


private lemma timeSymm_timeSymm (q : ℕ) (T : Fin q → I × I) :
    timeSymm q (timeSymm q T) = T := by
  funext i
  apply Prod.ext
  · exact unitInterval.symm_symm (T i).1
  · exact unitInterval.symm_symm (T i).2

private lemma continuous_timeSymm (q : ℕ) : Continuous (timeSymm q) := by
  apply continuous_pi
  intro i
  have h1 : Continuous (fun T : Fin q → I × I => (T i).1) :=
    continuous_fst.comp (continuous_apply i)
  have h2 : Continuous (fun T : Fin q → I × I => (T i).2) :=
    continuous_snd.comp (continuous_apply i)
  exact (unitInterval.continuous_symm.comp h1).prodMk
    (unitInterval.continuous_symm.comp h2)

private lemma measurable_wordCode_fixed (n : ℕ) (r : ℝ) (k : ℕ → ℕ) (b : Fin 2) :
    Measurable (fun z : I × I => wordCode n r k b z) := by
  classical
  let F : ℕ × ℕ → ℝ := fun p =>
    (if b = 0 then wordLoopDist k p.1 p.2 else wordLabelVar k p.1 p.2) / r
  have hF : Measurable F := measurable_of_countable F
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
  have hEq : (fun z : I × I => wordCode n r k b z) = F ∘ ψ := by
    funext z
    simp [wordCode, ψ, F]
  rw [hEq]
  exact hF.comp hψ

private lemma measurable_wordLargeDist_fixed (n : ℕ) (r ε : ℝ) (k : ℕ → ℕ) :
    Measurable (fun z : I × I => wordLargeDist n r ε k z) := by
  classical
  let F : ℕ × ℕ → ℝ := fun p =>
    (∑ j ∈ Finset.range n,
      if ε < ((k j : ℝ) - 1) / r then
        distCost (residualGap k p.1 p.2 j) (k j : ℝ)
      else 0) / r
  have hF : Measurable F := measurable_of_countable F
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
  have hEq : (fun z : I × I => wordLargeDist n r ε k z) = F ∘ ψ := by
    funext z
    simp [wordLargeDist, ψ, F, Finset.sum_div]
  rw [hEq]
  exact hF.comp hψ

private abbrev WordState (n : ℕ) := (Fin n → ℕ) × Equiv.Perm (Fin n)
private abbrev TimeState (q : ℕ) := Fin q → I × I
private abbrev CodeState (q : ℕ) := (Fin q → I × I) × ((Fin q → ℝ) × (Fin q → ℝ))
private abbrev PairState (q : ℕ) := (Fin q → I × I) × (Fin q → ℝ)

private lemma measurable_wordCode_rotated (n : ℕ) (r : ℝ) (q : ℕ) (i : Fin q)
    (ω : WordState n) :
    Measurable (fun T : TimeState q => wordCode n r (rotatedWord minIndex ω) 0 (T i)) :=
  (measurable_wordCode_fixed n r (rotatedWord minIndex ω) 0).comp (measurable_pi_apply i)

private lemma measurable_wordLargeDist_rotated (n : ℕ) (r ε : ℝ) (q : ℕ) (i : Fin q)
    (ω : WordState n) :
    Measurable (fun T : TimeState q => wordLargeDist n r ε (rotatedWord minIndex ω) (T i)) :=
  (measurable_wordLargeDist_fixed n r ε (rotatedWord minIndex ω)).comp (measurable_pi_apply i)

private lemma measurable_codeLargeAt_slice (n : ℕ) (r ε : ℝ) (q : ℕ) (ω : WordState n) :
    Measurable (fun T : TimeState q =>
      codeLargeAt (q := q) n r ε (rotatedWord minIndex ω) T) := by
  apply Measurable.prodMk
  · rw [measurable_pi_iff]
    intro i
    exact measurable_wordCode_rotated n r q i ω
  · rw [measurable_pi_iff]
    intro i
    exact measurable_wordLargeDist_rotated n r ε q i ω

private lemma measurable_codeLargeAt (n : ℕ) (r ε : ℝ) (q : ℕ) :
    Measurable (fun p : WordState n × TimeState q =>
      codeLargeAt (q := q) n r ε (rotatedWord minIndex p.1) p.2) := by
  classical
  have h0 : Measurable (fun p : WordState n × TimeState q =>
      fun i : Fin q => wordCode n r (rotatedWord minIndex p.1) 0 (p.2 i)) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_from_prod_countable_right
      (f := fun p : WordState n × TimeState q =>
        wordCode n r (rotatedWord minIndex p.1) 0 (p.2 i))
      (fun ω => measurable_wordCode_rotated n r q i ω)
  have h1 : Measurable (fun p : WordState n × TimeState q =>
      fun i : Fin q => wordLargeDist n r ε (rotatedWord minIndex p.1) (p.2 i)) := by
    rw [measurable_pi_iff]
    intro i
    exact measurable_from_prod_countable_right
      (f := fun p : WordState n × TimeState q =>
        wordLargeDist n r ε (rotatedWord minIndex p.1) (p.2 i))
      (fun ω => measurable_wordLargeDist_rotated n r ε q i ω)
  exact h0.prodMk h1

private lemma arrangedLaw_codeLarge_S_invariant {n : ℕ} (hn : 0 < n) {r ε : ℝ} {q : ℕ}
    (ν : Measure (Fin n → ℕ)) [IsProbabilityMeasure ν]
    (hsum : ∀ᵐ x ∂ν, ∑ i, x i + 1 = n) :
    ((arrangedLaw ν).prod (timeLaw q)).map
      (fun w : WordState n × TimeState q =>
        (timeSymm q w.2, codeLargeAt (q := q) n r ε (rotatedWord minIndex w.1) w.2)) =
    ((arrangedLaw ν).prod (timeLaw q)).map
      (fun w : WordState n × TimeState q =>
        (w.2, codeLargeAt (q := q) n r ε (rotatedWord minIndex w.1) w.2)) := by
  classical
  let μ := arrangedLaw ν
  let Θ := timeLaw q
  let X : WordState n × TimeState q → CodeState q :=
    fun w => (w.2, codeLargeAt (q := q) n r ε (rotatedWord minIndex w.1) w.2)
  let Y : WordState n × TimeState q → CodeState q :=
    fun w => (w.2, codeLargeAt (q := q) n r ε (rotatedWord minIndex w.1) (timeSymm q w.2))
  let P : WordState n × TimeState q → WordState n × TimeState q :=
    fun w => (w.1, timeSymm q w.2)
  let S : CodeState q → CodeState q :=
    fun z => (timeSymm q z.1, z.2)
  have hY : (μ.prod Θ).map Y = (μ.prod Θ).map X :=
    arrangedLaw_codeLarge_reflect (n := n) hn (r := r) (ε := ε) (q := q) (ν := ν) hsum
  have hP : MeasurePreserving P (μ.prod Θ) (μ.prod Θ) := by
    have h := (MeasurePreserving.id μ).prod (measurePreserving_timeSymm q)
    have hfun : (Prod.map id (timeSymm q) :
        WordState n × TimeState q → WordState n × TimeState q) = P := by
      funext w
      rfl
    rw [hfun] at h
    exact h
  have hSmeas : Measurable S :=
    ((continuous_timeSymm q).measurable.comp measurable_fst).prodMk measurable_snd
  have hXmeas : Measurable X :=
    measurable_snd.prodMk (measurable_codeLargeAt n r ε q)
  have hYmeas : Measurable Y := by
    refine measurable_snd.prodMk ?_
    exact measurable_from_prod_countable_right
      (f := fun w : WordState n × TimeState q =>
        codeLargeAt (q := q) n r ε (rotatedWord minIndex w.1) (timeSymm q w.2))
      (fun ω => (measurable_codeLargeAt_slice n r ε q ω).comp
        (continuous_timeSymm q).measurable)
  have hcomp : S ∘ X = Y ∘ P := by
    funext w
    simp only [Function.comp_apply, S, X, Y, P]
    rw [timeSymm_timeSymm q w.2]
  have hSinv : ((μ.prod Θ).map X).map S = (μ.prod Θ).map X := by
    calc
      ((μ.prod Θ).map X).map S
          = (μ.prod Θ).map (S ∘ X) := by rw [Measure.map_map hSmeas hXmeas]
      _ = (μ.prod Θ).map (Y ∘ P) := by rw [hcomp]
      _ = ((μ.prod Θ).map P).map Y := by rw [← Measure.map_map hYmeas hP.measurable]
      _ = (μ.prod Θ).map Y := by rw [hP.map_eq]
      _ = (μ.prod Θ).map X := hY
  change (μ.prod Θ).map (S ∘ X) = (μ.prod Θ).map X
  rw [← Measure.map_map hSmeas hXmeas]
  exact hSinv


private noncomputable abbrev pathCutoffState (ε : ℝ) (q : ℕ)
    (w : D 1 ℝ × TimeState q) : CodeState q :=
  (w.2, (fun i : Fin q => pathCode w.1 0 (w.2 i)),
    fun i : Fin q => cutoffCode distCost 0 ε w.1
      (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))

private noncomputable abbrev pathPairState (q : ℕ)
    (w : D 1 ℝ × TimeState q) : PairState q :=
  (w.2, fun i : Fin q => pathLoopDist (1 / 2) w.1
    (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))

private abbrev sCode (q : ℕ) : CodeState q → CodeState q :=
  fun z => (timeSymm q z.1, z.2)

private abbrev sPair (q : ℕ) : PairState q → PairState q :=
  fun z => (timeSymm q z.1, z.2)

private lemma continuous_sCode (q : ℕ) : Continuous (sCode q) :=
  ((continuous_timeSymm q).comp continuous_fst).prodMk continuous_snd

private lemma continuous_sPair (q : ℕ) : Continuous (sPair q) :=
  ((continuous_timeSymm q).comp continuous_fst).prodMk continuous_snd

private noncomputable def supAbs (f : D 1 ℝ) : ℝ := ⨆ u : I, |f u|

private lemma bddAbove_range_abs (f : D 1 ℝ) :
    BddAbove (Set.range fun u : I => |f u|) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  let t0 : I := ⟨0, by norm_num⟩
  refine ⟨|f t0| + C, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hd : dist (f u) (f t0) ≤ C := hC u t0
  have hdu : |f u - f t0| ≤ C := by
    simpa [Real.dist_eq] using hd
  calc
    |f u| = |(f u - f t0) + f t0| := by ring_nf
    _ ≤ |f u - f t0| + |f t0| := abs_add_le _ _
    _ ≤ C + |f t0| := by linarith
    _ = |f t0| + C := by ring

private lemma abs_supAbs_sub_le_iSup_dist (f g : D 1 ℝ) (lam : TimeChange 1) :
    |supAbs f - supAbs g| ≤ ⨆ t : I, dist (f t) (g (lam t)) := by
  let t0 : I := ⟨0, by norm_num⟩
  let d : ℝ := ⨆ t : I, dist (f t) (g (lam t))
  have hdbdd : BddAbove (Set.range fun t : I => dist (f t) (g (lam t))) :=
    bddAbove_range_dist f g lam
  have hd (t : I) : dist (f t) (g (lam t)) ≤ d := le_ciSup hdbdd t
  have hgbddLam : BddAbove (Set.range fun t : I => |g (lam t)|) := by
    obtain ⟨b, hb⟩ := bddAbove_range_abs g
    refine ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hb ⟨lam t, rfl⟩
  have hcomp : (⨆ t : I, |g (lam t)|) = ⨆ t : I, |g t| :=
    Equiv.iSup_comp (g := fun t : I => |g t|) lam.toEquiv
  have hup₁ : supAbs f ≤ d + supAbs g := by
    change (⨆ u : I, |f u|) ≤ d + (⨆ t : I, |g t|)
    rw [← hcomp]
    refine csSup_le ⟨_, ⟨t0, rfl⟩⟩ ?_
    rintro _ ⟨t, rfl⟩
    have htri : |f t| - |g (lam t)| ≤ |f t - g (lam t)| :=
      abs_sub_abs_le_abs_sub (f t) (g (lam t))
    have hdabs : |f t - g (lam t)| ≤ d := by
      simpa [Real.dist_eq] using hd t
    have hg_le : |g (lam t)| ≤ ⨆ s : I, |g (lam s)| := le_ciSup hgbddLam t
    linarith
  have hup₂ : supAbs g ≤ d + supAbs f := by
    change (⨆ t : I, |g t|) ≤ d + (⨆ s : I, |f s|)
    rw [← hcomp]
    refine csSup_le ⟨_, ⟨t0, rfl⟩⟩ ?_
    rintro _ ⟨t, rfl⟩
    have htri : |g (lam t)| - |f t| ≤ |g (lam t) - f t| :=
      abs_sub_abs_le_abs_sub (g (lam t)) (f t)
    have hdabs : |g (lam t) - f t| ≤ d := by
      have h := hd t
      have h' : |f t - g (lam t)| ≤ d := by simpa [Real.dist_eq] using h
      simpa [abs_sub_comm] using h'
    have hf_le : |f t| ≤ ⨆ s : I, |f s| := le_ciSup (bddAbove_range_abs f) t
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma lipschitzWith_one_supAbs : LipschitzWith 1 supAbs := by
  apply LipschitzWith.mk_one
  intro f g
  rw [dist_eq_j1Dist]
  change |supAbs f - supAbs g| ≤ j1Dist f g
  rw [j1Dist]
  refine le_csInf ⟨_, ⟨OrderIso.refl _, rfl⟩⟩ ?_
  rintro x ⟨lam, rfl⟩
  exact (abs_supAbs_sub_le_iSup_dist f g lam).trans (le_max_right _ _)

private lemma exists_eventual_bound_of_tendstoInDistribution
    {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    {μ : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X' : ∀ n, Ω' n → D 1 ℝ} {Q' : Measure (D 1 ℝ)} [IsProbabilityMeasure Q']
    (hX : TendstoInDistribution X' atTop (fun f : D 1 ℝ => f) μ Q') :
    ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      μ j {ω | ∃ u : I, A < |X' j ω u|} ≤ ENNReal.ofReal η := by
  intro η hη
  let s : ℕ → Set (D 1 ℝ) := fun n => {f | (n : ℝ) ≤ supAbs f}
  have hs_meas : ∀ n, MeasurableSet (s n) := fun n =>
    measurableSet_le measurable_const lipschitzWith_one_supAbs.continuous.measurable
  have hAnti : Antitone s := by
    intro m n hmn f hf
    dsimp [s] at hf ⊢
    exact le_trans (Nat.cast_le.mpr hmn) hf
  have hInter : (⋂ n, s n) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨n, hn⟩ := exists_nat_gt (supAbs f)
    have hfn : (n : ℝ) ≤ supAbs f := by
      simpa [s] using Set.mem_iInter.mp hf n
    exact not_le_of_gt hn hfn
  have hlim : Tendsto (fun n => Q' (s n)) atTop (𝓝 (Q' (⋂ n, s n))) :=
    tendsto_measure_iInter_atTop (μ := Q') (s := s)
      (fun n => (hs_meas n).nullMeasurableSet) hAnti ⟨0, measure_ne_top _ _⟩
  have hlim0 : Tendsto (fun n => Q' (s n)) atTop (𝓝 0) := by
    simpa [hInter] using hlim
  have hev : ∀ᶠ n in atTop, Q' (s n) < ENNReal.ofReal η :=
    hlim0.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hη))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let F : Set (D 1 ℝ) := {f | (N : ℝ) ≤ supAbs f}
  have hFclosed : IsClosed F :=
    isClosed_le continuous_const lipschitzWith_one_supAbs.continuous
  have hFmeas : MeasurableSet F := hFclosed.measurableSet
  let P : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j => ⟨(μ j).map (X' j), inferInstance⟩
  let Qpm : ProbabilityMeasure (D 1 ℝ) := ⟨Q', inferInstance⟩
  have hPQ : Tendsto P atTop (𝓝 Qpm) := by
    simpa [P, Qpm, Measure.map_id] using hX.tendsto
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hPQ hFclosed
  have hQN : (Qpm : Measure (D 1 ℝ)) F < ENNReal.ofReal η := by
    simpa [Qpm, s, F] using hN N le_rfl
  have hlimsup_lt :
      atTop.limsup (fun j => (P j : Measure (D 1 ℝ)) F) < ENNReal.ofReal η :=
    lt_of_le_of_lt hport hQN
  have hev_bound : ∀ᶠ j in atTop,
      ((P j : Measure (D 1 ℝ)) F < ENNReal.ofReal η) :=
    eventually_lt_of_limsup_lt hlimsup_lt
  refine ⟨(N : ℝ), ?_⟩
  filter_upwards [hev_bound] with j hj
  have hsubset : {ω : Ω' j | ∃ u : I, (N : ℝ) < |X' j ω u|} ⊆ X' j ⁻¹' F := by
    rintro ω ⟨u, hu⟩
    have hle : |X' j ω u| ≤ supAbs (X' j ω) := le_ciSup (bddAbove_range_abs (X' j ω)) u
    exact le_of_lt (lt_of_lt_of_le hu hle)
  calc
    μ j {ω | ∃ u : I, (N : ℝ) < |X' j ω u|} ≤ μ j (X' j ⁻¹' F) := measure_mono hsubset
    _ = ((μ j).map (X' j)) F := by
      rw [Measure.map_apply_of_aemeasurable (hX.forall_aemeasurable j) hFmeas]
    _ = (P j : Measure (D 1 ℝ)) F := rfl
    _ ≤ ENNReal.ofReal η := hj.le

private lemma aemeasurable_of_map_countable_source
    {α β γ : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Countable α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [MeasurableSpace γ]
    (μ : Measure α) (g : α → β) (h : β → γ) :
    AEMeasurable h (μ.map g) := by
  classical
  have hgmeas : Measurable g := Measurable.of_discrete
  have hsum : μ = Measure.sum (fun a : α => μ {a} • Measure.dirac a) :=
    (Measure.sum_smul_dirac μ).symm
  have hmap : μ.map g = Measure.sum (fun a : α => μ {a} • Measure.dirac (g a)) := by
    calc
      μ.map g = (Measure.sum (fun a : α => μ {a} • Measure.dirac a)).map g := by
        rw [Measure.sum_smul_dirac]
      _ = Measure.sum (fun a : α => (μ {a} • Measure.dirac a).map g) := by
        rw [Measure.map_sum (hgmeas.aemeasurable (μ := Measure.sum _))]
      _ = Measure.sum (fun a : α => μ {a} • Measure.dirac (g a)) := by
        congr 1
        funext a
        rw [Measure.map_smul (μ {a}) hgmeas.aemeasurable, Measure.map_dirac]
  rw [hmap, aemeasurable_sum_measure_iff]
  intro a
  exact (aemeasurable_dirac (a := g a) (f := h)).smul_measure (μ {a})

private lemma tendstoInDistribution_comp_of_ae_continuousAt
    {E F : Type*} [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [PseudoMetricSpace F] [MeasurableSpace F] [BorelSpace F]
    {Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω' n)]
    {μ : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X' : ∀ n, Ω' n → E} {Q' : Measure E} [IsProbabilityMeasure Q']
    {h : E → F}
    (hX : TendstoInDistribution X' atTop id μ Q')
    (hhmeas : ∀ n, AEMeasurable h ((μ n).map (X' n)))
    (hhcont : ∀ᵐ x ∂Q', ContinuousAt h x) :
    TendstoInDistribution (fun n => h ∘ X' n) atTop id μ (Q'.map h) := by
  have hXmeas : ∀ n, AEMeasurable (X' n) (μ n) := hX.forall_aemeasurable
  have hhcomp : ∀ n, AEMeasurable (h ∘ X' n) (μ n) := fun n =>
    (hhmeas n).comp_aemeasurable (hXmeas n)
  have hcompmap : ∀ n, (μ n).map (h ∘ X' n) = ((μ n).map (X' n)).map h := fun n =>
    ((hhmeas n).map_map_of_aemeasurable (hXmeas n)).symm
  refine ⟨hhcomp, aemeasurable_id, ?_⟩
  let P : ℕ → ProbabilityMeasure E := fun n => ⟨(μ n).map (X' n), inferInstance⟩
  let Qp : ProbabilityMeasure E := ⟨Q', inferInstance⟩
  have hX_tend : Tendsto P atTop (𝓝 Qp) := by
    simpa [P, Qp, Measure.map_id] using hX.tendsto
  have hstep := BGW.Probability.tendsto_map_of_ae_continuousAt hX_tend hhmeas hhcont
  simpa [ProbabilityMeasure.map, hcompmap, P, Qp, Measure.map_id] using hstep

private lemma tendsto_cubic_succ :
    Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ 3) atTop atTop := by
  have h1 : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  exact (tendsto_pow_atTop (n := 3) (by norm_num)).comp h1

private lemma tendsto_succ_nat : Tendsto (fun j : ℕ => j + 1) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id

private lemma wordLargeDist_limit_S_invariant
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T' : LevyTriple} {X' : Ω' → DLoc} {Q' : ProbabilityMeasure (D 1 ℝ)}
    (hT : T'.Admissible) (hX : IsLevyProcess T' X' P') (hint : HasIntegrableCharFun X' P')
    (hQ : IsBridgeLaw X' P' Q') {ε : ℝ} (hε : 0 < ε)
    (hεQ : ∀ᵐ (f : D 1 ℝ) ∂((Q' : Measure (D 1 ℝ)).map vervaatD),
      ∀ u : I, f u - Function.leftLim f u ≠ ε) (q : ℕ) :
    AEMeasurable (pathCutoffState ε q)
        ((((Q' : Measure (D 1 ℝ)).map vervaatD).prod (timeLaw q))) ∧
      (((((Q' : Measure (D 1 ℝ)).map vervaatD).prod (timeLaw q)).map
        (pathCutoffState ε q)).map (sCode q)) =
        ((((Q' : Measure (D 1 ℝ)).map vervaatD).prod (timeLaw q)).map
          (pathCutoffState ε q)) := by
  classical
  let Qrot : Measure (D 1 ℝ) := (Q' : Measure (D 1 ℝ)).map vervaatD
  let r : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ 3
  let N : ℕ → ℕ := fun j => (j + 1) ^ 5
  let m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ := fun _ => minIndex
  rcases IsBridgeLaw.exists_tendsto_arrangedWords hT hX hint hQ with ⟨ν, hprob, hsum, hdeg, hlim⟩
  have reflectedTimesNuProb : ∀ j, IsProbabilityMeasure (ν j) := hprob
  have hpath0 : TendstoInDistribution
      (fun j (ω : WordState (N j)) => arrangedPath (r j) ω) atTop
      (fun f : D 1 ℝ => f) (fun j => arrangedLaw (ν j)) (Q' : Measure (D 1 ℝ)) := by
    refine ⟨fun j => AEMeasurable.of_discrete, aemeasurable_id, ?_⟩
    let P0 : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j =>
      ⟨(arrangedLaw (ν j)).map (arrangedPath (r j)), inferInstance⟩
    let Q0 : ProbabilityMeasure (D 1 ℝ) := ⟨(Q' : Measure (D 1 ℝ)).map id, inferInstance⟩
    change Tendsto P0 atTop (𝓝 Q0)
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto (Ω := D 1 ℝ) ℝ]
    intro F
    have hint' : ∀ j : ℕ,
        ∫ ω, F ω ∂((P0 j : ProbabilityMeasure (D 1 ℝ)) : Measure (D 1 ℝ)) =
          ∫ ω, F (arrangedPath (r j) ω) ∂arrangedLaw (ν j) := by
      intro j
      change ∫ ω, F ω ∂((arrangedLaw (ν j)).map (arrangedPath (r j))) =
        ∫ ω, F (arrangedPath (r j) ω) ∂arrangedLaw (ν j)
      exact integral_map (AEMeasurable.of_discrete)
        F.continuous.measurable.aestronglyMeasurable
    have hQ0 : (Q0 : Measure (D 1 ℝ)) = (Q' : Measure (D 1 ℝ)) := by
      simp [Q0]
    simpa [arrangedLaw, arrangedPath, r, N, hint', hQ0] using hlim F
  have hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η :=
    exists_eventual_bound_of_tendstoInDistribution hpath0
  have hpath_rot : TendstoInDistribution
      (fun j (ω : WordState (N j)) =>
        wordPath (N j) (r j) (rotatedWord minIndex ω)) atTop
      (fun f : D 1 ℝ => f) (fun j => arrangedLaw (ν j)) Qrot := by
    have hcomp := tendstoInDistribution_comp_of_ae_continuousAt
      (hX := hpath0) (h := vervaatD)
      (hhmeas := fun j => aemeasurable_of_map_countable_source (arrangedLaw (ν j))
        (arrangedPath (r j)) vervaatD)
      (hhcont := IsBridgeLaw.ae_continuousAt_vervaatD (Q := (Q' : Measure (D 1 ℝ))) hT hX hint hQ)
    refine hcomp.congr ?_ Filter.EventuallyEq.rfl
    intro j
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hsum j)] with ω hω
    simpa only [Function.comp_apply, arrangedPath, rotatedWord] using
      vervaatD_wordPath ω.1 hω ω.2 (by positivity : 0 < r j)
  have hjump_rot : ∀ᵐ f ∂Qrot, NoNegJump f := by
    change ∀ᵐ f ∂((Q' : Measure (D 1 ℝ)).map vervaatD), NoNegJump f
    rw [MeasureTheory.ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump]
    exact IsBridgeLaw.ae_noNegJump_vervaatD (Q := (Q' : Measure (D 1 ℝ))) hT hX hint hQ
  have hword := tendstoInDistribution_wordLargeDist
    (N := N) (r := r) (ν := ν) (Q := Qrot)
    tendsto_cubic_succ hsum hbdd tendsto_succ_nat hdeg m hjump_rot hpath_rot hε hεQ q
  have hae : AEMeasurable (pathCutoffState ε q) (Qrot.prod (timeLaw q)) :=
    hword.aemeasurable_limit
  refine ⟨?_, ?_⟩
  · change AEMeasurable (pathCutoffState ε q) (Qrot.prod (timeLaw q))
    exact hae
  · let μ : ∀ j, Measure (WordState (N j) × TimeState q) :=
      fun j => (arrangedLaw (ν j)).prod (timeLaw q)
    let W : ∀ j, WordState (N j) × TimeState q → CodeState q := fun j w =>
      (w.2, codeLargeAt (q := q) (N j) (r j) ε (rotatedWord minIndex w.1) w.2)
    have hWmeas : ∀ j, Measurable (W j) := fun j =>
      measurable_snd.prodMk (measurable_codeLargeAt (N j) (r j) ε q)
    have hWj_Sinv : ∀ j, ((μ j).map (W j)).map (sCode q) = (μ j).map (W j) := by
      intro j
      have hfin := arrangedLaw_codeLarge_S_invariant (n := N j) (by positivity : 0 < N j)
        (r := r j) (ε := ε) (q := q) (ν := ν j) (hsum j)
      have hcomp : (fun w : WordState (N j) × TimeState q =>
          (timeSymm q w.2, codeLargeAt (q := q) (N j) (r j) ε
            (rotatedWord minIndex w.1) w.2)) = sCode q ∘ W j := by
        funext w
        rfl
      rw [hcomp] at hfin
      rw [Measure.map_map (continuous_sCode q).measurable (hWmeas j)]
      exact hfin
    let Pj : ∀ j, ProbabilityMeasure (CodeState q) := fun j =>
      ⟨(μ j).map (W j), inferInstance⟩
    let Plim : ProbabilityMeasure (CodeState q) :=
      ⟨(Qrot.prod (timeLaw q)).map (pathCutoffState ε q), inferInstance⟩
    have hlim' : Tendsto Pj atTop (𝓝 Plim) := by
      simpa [Pj, Plim, μ, W, timeLaw] using hword.tendsto
    have hPj_Sinv : ∀ j, (Pj j).map (sCode q) = Pj j := by
      intro j
      apply Subtype.ext
      change ((μ j).map (W j)).map (sCode q) = (μ j).map (W j)
      exact hWj_Sinv j
    have hmap_lim : Tendsto (fun j => (Pj j).map (sCode q)) atTop (𝓝 (Plim.map (sCode q))) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Pj Plim hlim' (continuous_sCode q)
    have hPj_eq : (fun j => (Pj j).map (sCode q)) = Pj := funext hPj_Sinv
    rw [hPj_eq] at hmap_lim
    have hPlim_eq : Plim.map (sCode q) = Plim := tendsto_nhds_unique hmap_lim hlim'
    have hmeas_eq : (((Qrot.prod (timeLaw q)).map (pathCutoffState ε q)).map (sCode q)) =
        (Qrot.prod (timeLaw q)).map (pathCutoffState ε q) := by
      have := congrArg (fun p : ProbabilityMeasure (CodeState q) => (p : Measure (CodeState q))) hPlim_eq
      simpa [Plim, ProbabilityMeasure.map] using this
    change ((Qrot.prod (timeLaw q)).map (pathCutoffState ε q)).map (sCode q) =
      (Qrot.prod (timeLaw q)).map (pathCutoffState ε q)
    exact hmeas_eq


private lemma exists_good_cutoffs (Q : Measure (D 1 ℝ)) [IsProbabilityMeasure Q] :
    ∃ e : ℕ → ℝ, (∀ k, 0 < e k) ∧
      (∀ k, Q {f : D 1 ℝ | ∃ t : I, f t - Function.leftLim f t = e k} = 0) ∧
      Tendsto e atTop (𝓝 0) := by
  classical
  let S : Set ℝ := {ε | 0 < ε ∧ Q {f : D 1 ℝ | ∃ t : I, f t - Function.leftLim f t = ε} ≠ 0}
  have hS : S.Countable := countable_setOf_measure_jumpSize_ne_zero Q
  have hDense : Dense Sᶜ := Set.Countable.dense_compl ℝ hS
  have hnonempty : ∀ k : ℕ, ∃ x : ℝ, 0 < x ∧ x < 1 / ((k : ℝ) + 1) ∧ x ∉ S := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨x, hxS, hxIoo⟩ :=
      hDense.exists_mem_open (s := Sᶜ) isOpen_Ioo (Set.nonempty_Ioo.mpr hpos)
    exact ⟨x, hxIoo.1, hxIoo.2, hxS⟩
  choose e he using hnonempty
  refine ⟨e, fun k => (he k).1, ?_, ?_⟩
  · intro k
    have hnot : e k ∉ S := (he k).2.2
    have hpos : 0 < e k := (he k).1
    by_contra hne
    exact hnot ⟨hpos, hne⟩
  · have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact squeeze_zero (fun k => (he k).1.le) (fun k => (he k).2.1.le) h1

private lemma ae_leftLim_eq_I (f : D 1 ℝ) :
    ∀ᵐ v : I, Function.leftLim f v = f v := by
  rw [ae_iff]
  exact (countable_setOf_jump_ne f).measure_zero volume

private lemma continuousAt_of_leftLim_eq {p : D 1 ℝ} {t : I}
    (hp : Function.leftLim p t = p t) : ContinuousAt p t := by
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · show Tendsto p (𝓝[<] t) (𝓝 (p t))
    simpa [hp] using (isCadlag p).tendsto_nhdsLT_leftLim t
  · exact (isCadlag p).isRightContinuous t

private lemma ae_continuousAt_timeLaw {f : D 1 ℝ} (q : ℕ) :
    ∀ᵐ T ∂timeLaw q, ∀ i : Fin q, ContinuousAt f (T i).1 ∧ ContinuousAt f (T i).2 := by
  have hcoord : ∀ᵐ z : I × I ∂(volume : Measure (I × I)),
      ContinuousAt f z.1 ∧ ContinuousAt f z.2 := by
    have hfst : MeasurePreserving (fun z : I × I => z.1) (volume : Measure (I × I)) (volume : Measure I) := by
      simpa only [Measure.volume_eq_prod I I] using
        measurePreserving_fst (μ := (volume : Measure I)) (ν := (volume : Measure I))
    have hsnd : MeasurePreserving (fun z : I × I => z.2) (volume : Measure (I × I)) (volume : Measure I) := by
      simpa only [Measure.volume_eq_prod I I] using
        measurePreserving_snd (μ := (volume : Measure I)) (ν := (volume : Measure I))
    have h1 : ∀ᵐ z ∂(volume : Measure (I × I)), Function.leftLim f z.1 = f z.1 :=
      hfst.quasiMeasurePreserving.ae (ae_leftLim_eq_I f)
    have h2 : ∀ᵐ z ∂(volume : Measure (I × I)), Function.leftLim f z.2 = f z.2 :=
      hsnd.quasiMeasurePreserving.ae (ae_leftLim_eq_I f)
    filter_upwards [h1, h2] with z hz1 hz2
    exact ⟨continuousAt_of_leftLim_eq hz1, continuousAt_of_leftLim_eq hz2⟩
  have hper : ∀ i : Fin q, ∀ᵐ T ∂timeLaw q,
      ContinuousAt f (T i).1 ∧ ContinuousAt f (T i).2 := by
    intro i
    exact (measurePreserving_eval (μ := fun _ : Fin q => (volume : Measure (I × I))) i)
      |>.quasiMeasurePreserving.ae hcoord
  exact Filter.eventually_all.2 hper

private lemma cutoffArray_ae_continuousAt {Qrot : Measure (D 1 ℝ)} [IsProbabilityMeasure Qrot]
    (hno : ∀ᵐ f ∂Qrot, NoNegJump f)
    {a : ℝ} {ε : ℝ} (hε : 0 < ε)
    (hεQ : ∀ᵐ (f : D 1 ℝ) ∂Qrot, ∀ u : I, f u - Function.leftLim f u ≠ ε) (q : ℕ) :
    ∀ᵐ w ∂(Qrot.prod (timeLaw q)),
      ContinuousAt (fun w : D 1 ℝ × TimeState q => fun i : Fin q =>
        cutoffCode distCost a ε w.1 (min (w.2 i).1 (w.2 i).2)
          (max (w.2 i).1 (w.2 i).2)) w := by
  have hgood : ∀ᵐ f ∂Qrot, NoNegJump f ∧ ∀ u : I, f u - Function.leftLim f u ≠ ε := by
    filter_upwards [hno, hεQ] with f h1 h2
    exact ⟨h1, h2⟩
  have hcontSet : MeasurableSet {w : D 1 ℝ × TimeState q |
      ContinuousAt (fun w : D 1 ℝ × TimeState q => fun i : Fin q =>
        cutoffCode distCost a ε w.1 (min (w.2 i).1 (w.2 i).2)
          (max (w.2 i).1 (w.2 i).2)) w} :=
    (IsGδ.setOfPred_continuousAt _).measurableSet
  rw [Measure.ae_prod_iff_ae_ae hcontSet]
  filter_upwards [hgood] with f hf
  filter_upwards [ae_continuousAt_timeLaw (f := f) q] with T hT
  refine continuousAt_pi' (f := fun w : D 1 ℝ × TimeState q => fun i : Fin q =>
    cutoffCode distCost a ε w.1 (min (w.2 i).1 (w.2 i).2)
      (max (w.2 i).1 (w.2 i).2)) ?_
  intro i
  have hcc := continuousAt_cutoffCode_dist (f := f) (s := (T i).1) (t := (T i).2)
    (hT i).1 (hT i).2 hε hf.2 a
  have h1 : Continuous (fun w : D 1 ℝ × TimeState q => (w.2 i).1) :=
    continuous_fst.comp ((continuous_apply i).comp continuous_snd)
  have h2 : Continuous (fun w : D 1 ℝ × TimeState q => (w.2 i).2) :=
    continuous_snd.comp ((continuous_apply i).comp continuous_snd)
  have hcoordCont : Continuous (fun w : D 1 ℝ × TimeState q =>
      (w.1, (w.2 i).1, (w.2 i).2)) :=
    continuous_fst.prodMk (h1.prodMk h2)
  exact hcc.comp (f := fun w : D 1 ℝ × TimeState q => (w.1, (w.2 i).1, (w.2 i).2))
    (x := (f, T)) hcoordCont.continuousAt

private lemma cutoffArray_aemeasurable {Qrot : Measure (D 1 ℝ)} [IsProbabilityMeasure Qrot]
    (hno : ∀ᵐ f ∂Qrot, NoNegJump f)
    {a : ℝ} {ε : ℝ} (hε : 0 < ε)
    (hεQ : ∀ᵐ (f : D 1 ℝ) ∂Qrot, ∀ u : I, f u - Function.leftLim f u ≠ ε) (q : ℕ) :
    AEMeasurable (fun w : D 1 ℝ × TimeState q => fun i : Fin q =>
      cutoffCode distCost a ε w.1 (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))
      (Qrot.prod (timeLaw q)) :=
  BGW.Probability.aemeasurable_of_ae_continuousAt
    (cutoffArray_ae_continuousAt hno hε hεQ q)

private lemma aemeasurable_cutoff_limit
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {Q : Measure E} [IsProbabilityMeasure Q] {J : Type*} [Fintype J]
    {G : ℝ → E → J → ℝ} {G₀ : E → J → ℝ} {S : Set ℝ}
    (hS : S.Countable)
    (hGc : ∀ ε > 0, ε ∉ S → ∀ᵐ f ∂Q, ContinuousAt (G ε) f)
    (hG : ∀ᵐ f ∂Q, Tendsto (fun ε => G ε f) (𝓝[>] 0) (𝓝 (G₀ f))) :
    AEMeasurable G₀ Q := by
  classical
  have hDense : Dense Sᶜ := Set.Countable.dense_compl ℝ hS
  have hnonempty : ∀ k : ℕ, ∃ x : ℝ, 0 < x ∧ x < 1 / ((k : ℝ) + 1) ∧ x ∉ S := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨x, hxS, hxIoo⟩ :=
      hDense.exists_mem_open (s := Sᶜ) isOpen_Ioo (Set.nonempty_Ioo.mpr hpos)
    exact ⟨x, hxIoo.1, hxIoo.2, hxS⟩
  choose e he using hnonempty
  have hepos : ∀ k, 0 < e k := fun k => (he k).1
  have hnotMem : ∀ k, e k ∉ S := fun k => (he k).2.2
  have hetend : Tendsto e atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    exact squeeze_zero (fun k => (he k).1.le) (fun k => (he k).2.1.le) h1
  have hGmeas : ∀ k, AEMeasurable (G (e k)) Q := fun k =>
    BGW.Probability.aemeasurable_of_ae_continuousAt (hGc (e k) (hepos k) (hnotMem k))
  have hlim : ∀ᵐ f ∂Q, Tendsto (fun k => G (e k) f) atTop (𝓝 (G₀ f)) := by
    filter_upwards [hG] with f hf
    have he_nhds : Tendsto e atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within e hetend
        (Filter.Eventually.of_forall fun k => show e k ∈ Set.Ioi (0 : ℝ) from hepos k)
    simpa [Function.comp_def] using hf.comp he_nhds
  exact aemeasurable_of_tendsto_metrizable_ae' hGmeas hlim

private lemma pathLoopArray_aemeasurable {Qrot : Measure (D 1 ℝ)} [IsProbabilityMeasure Qrot]
    (hno : ∀ᵐ f ∂Qrot, NoNegJump f) (a : ℝ) (q : ℕ) :
    AEMeasurable (fun w : D 1 ℝ × TimeState q => fun i : Fin q =>
      pathLoopDist a w.1 (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))
      (Qrot.prod (timeLaw q)) := by
  classical
  let S : Set ℝ := {ε | 0 < ε ∧ Qrot {f : D 1 ℝ | ∃ t : I, f t - Function.leftLim f t = ε} ≠ 0}
  have hS : S.Countable := countable_setOf_measure_jumpSize_ne_zero Qrot
  refine aemeasurable_cutoff_limit (Q := Qrot.prod (timeLaw q)) (S := S)
    (G := fun ε (w : D 1 ℝ × TimeState q) (i : Fin q) =>
      cutoffCode distCost a ε w.1 (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))
    (G₀ := fun (w : D 1 ℝ × TimeState q) (i : Fin q) =>
      pathLoopDist a w.1 (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))
    hS ?_ ?_
  · intro ε hε hεS
    have hzero : Qrot {f : D 1 ℝ | ∃ t : I, f t - Function.leftLim f t = ε} = 0 := by
      by_contra hne
      exact hεS ⟨hε, hne⟩
    have hεQ : ∀ᵐ (f : D 1 ℝ) ∂Qrot, ∀ u : I, f u - Function.leftLim f u ≠ ε := by
      rw [ae_iff]
      have hset : {f : D 1 ℝ | ¬ ∀ u : I, f u - Function.leftLim f u ≠ ε} =
          {f : D 1 ℝ | ∃ t : I, f t - Function.leftLim f t = ε} := by
        ext f
        simp only [Set.mem_ofPred_eq, not_forall, not_not]
      rw [hset]
      exact hzero
    exact cutoffArray_ae_continuousAt (Qrot := Qrot) (a := a) hno hε hεQ q
  · have hae : ∀ᵐ w ∂(Qrot.prod (timeLaw q)), NoNegJump w.1 :=
      (measurePreserving_fst (μ := Qrot) (ν := timeLaw q)).quasiMeasurePreserving.ae hno
    filter_upwards [hae] with w hw
    rw [tendsto_pi_nhds]
    intro i
    exact NoNegJump.tendsto_cutoffCode_dist (f := w.1)
      (s := min (w.2 i).1 (w.2 i).2) (t := max (w.2 i).1 (w.2 i).2) hw min_le_max a

private noncomputable abbrev pathCodeState (q : ℕ) (w : D 1 ℝ × TimeState q) : CodeState q :=
  (w.2, ((fun i : Fin q => pathLoopDist (1 / 2) w.1
      (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2)),
    fun i : Fin q => pathLoopDist 0 w.1
      (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2)))

private noncomputable abbrev pathOneState (q : ℕ) (w : D 1 ℝ × TimeState q) : PairState q :=
  (w.2, fun i : Fin q => pathLoopDist 1 w.1
    (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))

private noncomputable abbrev linMap (q : ℕ) : CodeState q → PairState q :=
  fun z => (z.1, fun i : Fin q => 2 * z.2.1 i - z.2.2 i)

private lemma continuous_linMap (q : ℕ) : Continuous (linMap q) := by
  apply Continuous.prodMk continuous_fst
  apply continuous_pi
  intro i
  exact (continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).sub
    ((continuous_apply i).comp (continuous_snd.comp continuous_snd))

private lemma pathCodeState_aemeasurable {Qrot : Measure (D 1 ℝ)} [IsProbabilityMeasure Qrot]
    (hno : ∀ᵐ f ∂Qrot, NoNegJump f) (q : ℕ) :
    AEMeasurable (pathCodeState (q := q)) (Qrot.prod (timeLaw q)) := by
  have h1 : AEMeasurable (fun w : D 1 ℝ × TimeState q => fun i : Fin q =>
      pathLoopDist (1 / 2) w.1 (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))
      (Qrot.prod (timeLaw q)) := pathLoopArray_aemeasurable hno (1 / 2) q
  have h2 : AEMeasurable (fun w : D 1 ℝ × TimeState q => fun i : Fin q =>
      pathLoopDist 0 w.1 (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))
      (Qrot.prod (timeLaw q)) := pathLoopArray_aemeasurable hno 0 q
  simpa only [pathCodeState] using measurable_snd.aemeasurable.prodMk (h1.prodMk h2)

private lemma pathLoopDist_one_eq (f : D 1 ℝ) (s t : I) :
    pathLoopDist 1 f s t = 2 * pathLoopDist (1 / 2) f s t - pathLoopDist 0 f s t := by
  unfold pathLoopDist
  ring

private lemma linMap_pathCodeState (q : ℕ) (w : D 1 ℝ × TimeState q) :
    linMap q (pathCodeState q w) = pathOneState q w := by
  apply Prod.ext
  · rfl
  · funext i
    exact (pathLoopDist_one_eq w.1 _ _).symm

private lemma pathLoopDist_one_S_invariant
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T' : LevyTriple} {X' : Ω' → DLoc} {Q' : ProbabilityMeasure (D 1 ℝ)}
    (hT : T'.Admissible) (hX : IsLevyProcess T' X' P') (hint : HasIntegrableCharFun X' P')
    (hQ : IsBridgeLaw X' P' Q') (q : ℕ) :
    let Qrot : Measure (D 1 ℝ) := (Q' : Measure (D 1 ℝ)).map vervaatD
    ((Qrot.prod (timeLaw q)).map (pathOneState q)).map (sPair q) =
      (Qrot.prod (timeLaw q)).map (pathOneState q) := by
  classical
  intro Qrot
  let μQ : Measure (D 1 ℝ × TimeState q) := Qrot.prod (timeLaw q)
  have hno : ∀ᵐ f ∂Qrot, NoNegJump f := by
    change ∀ᵐ f ∂((Q' : Measure (D 1 ℝ)).map vervaatD), NoNegJump f
    rw [MeasureTheory.ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump]
    exact IsBridgeLaw.ae_noNegJump_vervaatD (Q := (Q' : Measure (D 1 ℝ))) hT hX hint hQ
  obtain ⟨e, hepos, hezero, hetend⟩ := exists_good_cutoffs Qrot
  have he_nhds : Tendsto e atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within e hetend
      (Filter.Eventually.of_forall fun l => hepos l)
  have hcut_meas : ∀ l, AEMeasurable (pathCutoffState (e l) q) μQ := by
    intro l
    have hεQ : ∀ᵐ (f : D 1 ℝ) ∂Qrot, ∀ u : I, f u - Function.leftLim f u ≠ e l := by
      rw [ae_iff]
      have hset : {f : D 1 ℝ | ¬ ∀ u : I, f u - Function.leftLim f u ≠ e l} =
          {f : D 1 ℝ | ∃ t : I, f t - Function.leftLim f t = e l} := by
        ext f
        simp only [Set.mem_ofPred_eq, not_forall, not_not]
      rw [hset]
      exact hezero l
    exact (wordLargeDist_limit_S_invariant hT hX hint hQ (hepos l) hεQ q).1
  have hcut_Sinv : ∀ l, (μQ.map (pathCutoffState (e l) q)).map (sCode q) =
      μQ.map (pathCutoffState (e l) q) := by
    intro l
    have hεQ : ∀ᵐ (f : D 1 ℝ) ∂Qrot, ∀ u : I, f u - Function.leftLim f u ≠ e l := by
      rw [ae_iff]
      have hset : {f : D 1 ℝ | ¬ ∀ u : I, f u - Function.leftLim f u ≠ e l} =
          {f : D 1 ℝ | ∃ t : I, f t - Function.leftLim f t = e l} := by
        ext f
        simp only [Set.mem_ofPred_eq, not_forall, not_not]
      rw [hset]
      exact hezero l
    exact (wordLargeDist_limit_S_invariant hT hX hint hQ (hepos l) hεQ q).2
  have hconv_ae : ∀ᵐ w ∂μQ,
      Tendsto (fun l => pathCutoffState (e l) q w) atTop (𝓝 (pathCodeState (q := q) w)) := by
    have hae : ∀ᵐ w ∂μQ, NoNegJump w.1 :=
      (measurePreserving_fst (μ := Qrot) (ν := timeLaw q)).quasiMeasurePreserving.ae hno
    filter_upwards [hae] with w hw
    have hlim_array : Tendsto (fun l => fun i : Fin q =>
        cutoffCode distCost 0 (e l) w.1 (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))
        atTop (𝓝 (fun i : Fin q => pathLoopDist 0 w.1
          (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2))) := by
      rw [tendsto_pi_nhds]
      intro i
      exact (NoNegJump.tendsto_cutoffCode_dist (f := w.1)
        (s := min (w.2 i).1 (w.2 i).2) (t := max (w.2 i).1 (w.2 i).2)
        hw min_le_max (0 : ℝ)).comp he_nhds
    have hfirst : (fun i : Fin q => pathCode w.1 0 (w.2 i)) =
        fun i : Fin q => pathLoopDist (1 / 2) w.1
          (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2) := by
      funext i
      simp [pathCode]
    change Tendsto (fun l => (w.2, ((fun i : Fin q => pathCode w.1 0 (w.2 i)),
      (fun i : Fin q => cutoffCode distCost 0 (e l) w.1
        (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2)))))
      atTop (𝓝 (w.2, ((fun i : Fin q => pathLoopDist (1 / 2) w.1
        (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2)),
        (fun i : Fin q => pathLoopDist 0 w.1
          (min (w.2 i).1 (w.2 i).2) (max (w.2 i).1 (w.2 i).2)))))
    simp only [hfirst]
    exact Tendsto.prodMk_nhds tendsto_const_nhds (Tendsto.prodMk_nhds tendsto_const_nhds hlim_array)
  have hcode_meas : AEMeasurable (pathCodeState (q := q)) μQ :=
    pathCodeState_aemeasurable hno q
  have hconv := tendstoInDistribution_of_ae_tendsto hcut_meas hcode_meas hconv_ae
  let Pl : ∀ l, ProbabilityMeasure (CodeState q) := fun l =>
    ⟨μQ.map (pathCutoffState (e l) q), inferInstance⟩
  let Plim : ProbabilityMeasure (CodeState q) := ⟨μQ.map (pathCodeState (q := q)), inferInstance⟩
  have hTend : Tendsto Pl atTop (𝓝 Plim) := by
    simpa [Pl, Plim] using hconv.tendsto
  have hPl_Sinv : ∀ l, (Pl l).map (sCode q) = Pl l := by
    intro l
    apply Subtype.ext
    change (μQ.map (pathCutoffState (e l) q)).map (sCode q) =
      μQ.map (pathCutoffState (e l) q)
    exact hcut_Sinv l
  have hTendS : Tendsto (fun l => (Pl l).map (sCode q)) atTop (𝓝 (Plim.map (sCode q))) :=
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous Pl Plim hTend (continuous_sCode q)
  have hPl_eq : (fun l => (Pl l).map (sCode q)) = Pl := funext hPl_Sinv
  rw [hPl_eq] at hTendS
  have hPlim_eq : Plim.map (sCode q) = Plim := tendsto_nhds_unique hTendS hTend
  have hμ_lim_Sinv : (μQ.map (pathCodeState (q := q))).map (sCode q) =
      μQ.map (pathCodeState (q := q)) := by
    have := congrArg (fun p : ProbabilityMeasure (CodeState q) => (p : Measure (CodeState q))) hPlim_eq
    simpa [Plim, ProbabilityMeasure.map] using this
  have hlin_meas : Measurable (linMap q) := (continuous_linMap q).measurable
  have hsPair_meas : Measurable (sPair q) := (continuous_sPair q).measurable
  have hsCode_meas : Measurable (sCode q) := (continuous_sCode q).measurable
  have hlin_comm : sPair q ∘ linMap q = linMap q ∘ sCode q := by
    funext z
    rfl
  have hpathOne : μQ.map (pathOneState q) = (μQ.map (pathCodeState (q := q))).map (linMap q) := by
    have hcomp : linMap q ∘ pathCodeState (q := q) = pathOneState q :=
      funext (linMap_pathCodeState q)
    have hm := AEMeasurable.map_map_of_aemeasurable (μ := μQ) (f := pathCodeState (q := q)) (g := linMap q)
      (continuous_linMap q).measurable.aemeasurable hcode_meas
    rw [hcomp] at hm
    exact hm.symm
  calc
    ((μQ.map (pathOneState q)).map (sPair q))
        = (((μQ.map (pathCodeState (q := q))).map (linMap q)).map (sPair q)) := by rw [hpathOne]
    _ = (μQ.map (pathCodeState (q := q))).map (sPair q ∘ linMap q) := by
          rw [Measure.map_map hsPair_meas hlin_meas]
    _ = (μQ.map (pathCodeState (q := q))).map (linMap q ∘ sCode q) := by rw [hlin_comm]
    _ = ((μQ.map (pathCodeState (q := q))).map (sCode q)).map (linMap q) := by
          rw [Measure.map_map hlin_meas hsCode_meas]
    _ = (μQ.map (pathCodeState (q := q))).map (linMap q) := by rw [hμ_lim_Sinv]
    _ = μQ.map (pathOneState q) := hpathOne.symm

private lemma NoNegJump.pathLoopDist_comm' {f : D 1 ℝ} (hf : NoNegJump f) (a : ℝ) (ha : 0 ≤ a)
    (s t : I) : pathLoopDist a f s t = pathLoopDist a f t s := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := f) (a := a) hf ha
  have h1 : pathLoopDist a f s t = d.distance s t := by rw [← hd]
  have h2 : pathLoopDist a f t s = d.distance t s := by rw [← hd]
  rw [h1, h2, d.comm]

private lemma loopCode_one_eq_pathLoopDist_minmax {f : D 1 ℝ} (hf : NoNegJump f) (z : I × I) :
    loopCode 1 f z = pathLoopDist 1 f (min z.1 z.2) (max z.1 z.2) := by
  have hdist : (pathLoopPseudometric 1 f).distance = pathLoopDist 1 f := by
    obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := f) (a := 1) hf
      (by norm_num : (0 : ℝ) ≤ 1)
    unfold pathLoopPseudometric
    split_ifs with h
    · exact h.choose_spec
    · exact absurd ⟨d, hd⟩ h
  have hloop : loopCode 1 f z = pathLoopDist 1 f z.1 z.2 := by
    change (pathLoopPseudometric 1 f).distance z.1 z.2 = pathLoopDist 1 f z.1 z.2
    rw [hdist]
  rw [hloop]
  rcases le_total z.1 z.2 with hle | hle
  · rw [min_eq_left hle, max_eq_right hle]
  · rw [min_eq_right hle, max_eq_left hle]
    exact NoNegJump.pathLoopDist_comm' hf 1 (by norm_num) z.1 z.2

private lemma pathOneState_aemeasurable {Qrot : Measure (D 1 ℝ)} [IsProbabilityMeasure Qrot]
    (hno : ∀ᵐ f ∂Qrot, NoNegJump f) (q : ℕ) :
    AEMeasurable (pathOneState (q := q)) (Qrot.prod (timeLaw q)) := by
  have h1 := pathLoopArray_aemeasurable hno 1 q
  simpa only [pathOneState] using measurable_snd.aemeasurable.prodMk h1

/-- The looptree distances of the excursion at independent uniform times, taken jointly with these times, have the same
law as the distances at the reflected times. -/
theorem IsBridgeLaw.identDistrib_pathLoopDist_uniform_reflect
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    (q : ℕ) :
    IdentDistrib
      (fun w : D 1 ℝ × (Fin q → I × I) => (w.2, fun i : Fin q => loopCode 1 (vervaatD w.1) (w.2 i)))
      (fun w : D 1 ℝ × (Fin q → I × I) => (w.2, fun i : Fin q =>
        loopCode 1 (vervaatD w.1) (unitInterval.symm (w.2 i).1, unitInterval.symm (w.2 i).2)))
      ((Q : Measure (D 1 ℝ)).prod (Measure.pi fun _ => volume))
      ((Q : Measure (D 1 ℝ)).prod (Measure.pi fun _ => volume)) := by
  classical
  let Θ : Measure (Fin q → I × I) := timeLaw q
  let Qrot : Measure (D 1 ℝ) := (Q : Measure (D 1 ℝ)).map vervaatD
  let μQ : Measure (D 1 ℝ × TimeState q) := (Q : Measure (D 1 ℝ)).prod Θ
  let proj : D 1 ℝ × TimeState q → D 1 ℝ × TimeState q :=
    fun w => (vervaatD w.1, w.2)
  let R : D 1 ℝ × TimeState q → D 1 ℝ × TimeState q :=
    fun w => (vervaatD w.1, timeSymm q w.2)
  have hnoQ : ∀ᵐ f ∂(Q : Measure (D 1 ℝ)), NoNegJump (vervaatD f) :=
    IsBridgeLaw.ae_noNegJump_vervaatD hT hX hint hQ
  have hnoQprod : ∀ᵐ w ∂μQ, NoNegJump (vervaatD w.1) :=
    (measurePreserving_fst (μ := (Q : Measure (D 1 ℝ))) (ν := Θ)).quasiMeasurePreserving.ae hnoQ
  have hnoR : ∀ᵐ f ∂Qrot, NoNegJump f := by
    change ∀ᵐ f ∂((Q : Measure (D 1 ℝ)).map vervaatD), NoNegJump f
    rw [MeasureTheory.ae_map_iff measurable_vervaatD.aemeasurable measurableSet_noNegJump]
    exact hnoQ
  have hproj_meas : Measurable proj :=
    (measurable_vervaatD.comp measurable_fst).prodMk measurable_snd
  have hR_meas : Measurable R :=
    (measurable_vervaatD.comp measurable_fst).prodMk
      ((continuous_timeSymm q).measurable.comp measurable_snd)
  have hQmap : μQ.map proj = Qrot.prod Θ := by
    have h := Measure.map_prod_map (μa := (Q : Measure (D 1 ℝ))) (μc := timeLaw q)
      (f := vervaatD) (g := id) measurable_vervaatD measurable_id
    rw [Measure.map_id] at h
    have hfun : (Prod.map vervaatD id : D 1 ℝ × TimeState q → D 1 ℝ × TimeState q) = proj := by
      funext w
      rfl
    rw [hfun] at h
    simpa [Qrot, Θ, μQ] using h.symm
  have hRmap : μQ.map R = Qrot.prod Θ := by
    have h := Measure.map_prod_map (μa := (Q : Measure (D 1 ℝ))) (μc := timeLaw q)
      (f := vervaatD) (g := timeSymm q) measurable_vervaatD (continuous_timeSymm q).measurable
    rw [(measurePreserving_timeSymm q).map_eq] at h
    have hfun : (Prod.map vervaatD (timeSymm q) :
        D 1 ℝ × TimeState q → D 1 ℝ × TimeState q) = R := by
      funext w
      rfl
    rw [hfun] at h
    simpa [Qrot, Θ, μQ] using h.symm
  have hpathOne_ae : AEMeasurable (pathOneState (q := q)) (Qrot.prod Θ) :=
    pathOneState_aemeasurable hnoR q
  have hSinv_one : ((Qrot.prod Θ).map (pathOneState q)).map (sPair q) =
      (Qrot.prod Θ).map (pathOneState q) := by
    simpa [Qrot, Θ, timeLaw] using pathLoopDist_one_S_invariant hT hX hint hQ q
  let F1 : D 1 ℝ × TimeState q → PairState q :=
    fun w => (w.2, fun i : Fin q => loopCode 1 (vervaatD w.1) (w.2 i))
  let F2 : D 1 ℝ × TimeState q → PairState q :=
    fun w => (w.2, fun i : Fin q => loopCode 1 (vervaatD w.1) (timeSymm q w.2 i))
  have hF1_ae_proj : ∀ᵐ w ∂μQ, F1 w = (pathOneState q ∘ proj) w := by
    filter_upwards [hnoQprod] with w hw
    apply Prod.ext
    · rfl
    · funext i
      exact loopCode_one_eq_pathLoopDist_minmax hw (w.2 i)
  have hF1_meas : AEMeasurable F1 μQ := by
    have hg : AEMeasurable (pathOneState q) (μQ.map proj) := by
      rw [hQmap]
      exact hpathOne_ae
    have hcomp : AEMeasurable (pathOneState q ∘ proj) μQ :=
      AEMeasurable.comp_measurable hg hproj_meas
    exact hcomp.congr (hF1_ae_proj.mono fun w h => h.symm)
  have hF1 : μQ.map F1 = (Qrot.prod Θ).map (pathOneState q) := by
    have hg : AEMeasurable (pathOneState q) (μQ.map proj) := by
      rw [hQmap]
      exact hpathOne_ae
    have hm := AEMeasurable.map_map_of_aemeasurable (μ := μQ) (f := proj)
      (g := pathOneState q) hg hproj_meas.aemeasurable
    calc
      μQ.map F1 = μQ.map (pathOneState q ∘ proj) := by
        apply Measure.map_congr
        filter_upwards [hF1_ae_proj] with w hw
        exact hw
      _ = (μQ.map proj).map (pathOneState q) := hm.symm
      _ = (Qrot.prod Θ).map (pathOneState q) := by rw [hQmap]
  have hF2_ae_R : ∀ᵐ w ∂μQ, F2 w = (sPair q ∘ pathOneState q ∘ R) w := by
    filter_upwards [hnoQprod] with w hw
    apply Prod.ext
    · simp only [F2, Function.comp_apply, sPair, pathOneState, R]
      rw [timeSymm_timeSymm q w.2]
    · funext i
      exact loopCode_one_eq_pathLoopDist_minmax hw (timeSymm q w.2 i)
  have hF2_meas : AEMeasurable F2 μQ := by
    have hG_ae : AEMeasurable (sPair q ∘ pathOneState q) (μQ.map R) := by
      rw [hRmap]
      exact (continuous_sPair q).measurable.comp_aemeasurable hpathOne_ae
    have hcomp : AEMeasurable ((sPair q ∘ pathOneState q) ∘ R) μQ :=
      AEMeasurable.comp_measurable hG_ae hR_meas
    exact hcomp.congr (hF2_ae_R.mono fun w h => h.symm)
  have hF2 : μQ.map F2 = ((Qrot.prod Θ).map (pathOneState q)).map (sPair q) := by
    have hG_ae : AEMeasurable (sPair q ∘ pathOneState q) (μQ.map R) := by
      rw [hRmap]
      exact (continuous_sPair q).measurable.comp_aemeasurable hpathOne_ae
    have hm := AEMeasurable.map_map_of_aemeasurable (μ := μQ) (f := R)
      (g := sPair q ∘ pathOneState q) hG_ae hR_meas.aemeasurable
    calc
      μQ.map F2 = μQ.map ((sPair q ∘ pathOneState q) ∘ R) := by
        apply Measure.map_congr
        filter_upwards [hF2_ae_R] with w hw
        exact hw
      _ = (μQ.map R).map (sPair q ∘ pathOneState q) := hm.symm
      _ = (Qrot.prod Θ).map (sPair q ∘ pathOneState q) := by rw [hRmap]
      _ = ((Qrot.prod Θ).map (pathOneState q)).map (sPair q) := by
        have hp : AEMeasurable (pathOneState q) (Qrot.prod Θ) := hpathOne_ae
        have hs : AEMeasurable (sPair q) ((Qrot.prod Θ).map (pathOneState q)) :=
          (continuous_sPair q).measurable.aemeasurable
        exact (AEMeasurable.map_map_of_aemeasurable hs hp).symm
  have hmap_eq : μQ.map F1 = μQ.map F2 := by
    calc
      μQ.map F1 = (Qrot.prod Θ).map (pathOneState q) := hF1
      _ = ((Qrot.prod Θ).map (pathOneState q)).map (sPair q) := hSinv_one.symm
      _ = μQ.map F2 := hF2.symm
  refine ⟨hF1_meas, hF2_meas, ?_⟩
  simpa only [F1, F2, μQ, Θ, timeLaw, TimeState] using hmap_eq

end LevyMaps
