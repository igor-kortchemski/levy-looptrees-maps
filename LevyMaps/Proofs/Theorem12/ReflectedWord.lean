module

public import LevyMaps.Proofs.Theorem12.WordReflection
public import LevyMaps.Proofs.Theorem12.VervaatWord
public import LevyMaps.Proofs.Theorem12.PairCodes
public import LevyMaps.Proofs.Theorem12.WordCutoff
public import BGW.Tree.CycleLemma

/-!
# The reflection of a uniformly arranged word has the same law
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory

private lemma finRotate_val_rw {n : ℕ} (i : Fin n) :
    ((finRotate n i : Fin n) : ℕ) = ((i : ℕ) + 1) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    rcases i with ⟨k, hk⟩
    by_cases h : k < n
    · rw [finRotate_of_lt h]
      exact (Nat.mod_eq_of_lt (Nat.succ_lt_succ h)).symm
    · have hk' : k = n := by omega
      have hi : (⟨k, hk⟩ : Fin (n + 1)) = Fin.last n := by
        apply Fin.ext; simp [Fin.last, hk']
      rw [hi, finRotate_last]
      simp [Fin.last]

private lemma finRotate_pow_val_rw (n m : ℕ) (i : Fin n) :
    ((finRotate n ^ m) i : ℕ) = ((i : ℕ) + m) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val_rw, ih]
      rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma finRotate_pow_eq_one (n : ℕ) : finRotate n ^ n = 1 := by
  ext i
  rw [finRotate_pow_val_rw]
  simp [Nat.mod_eq_of_lt i.isLt]

private lemma finRotate_pow_mod (n m : ℕ) :
    finRotate n ^ m = finRotate n ^ (m % n) := by
  calc
    finRotate n ^ m = finRotate n ^ (m % n + n * (m / n)) := by rw [Nat.mod_add_div]
    _ = finRotate n ^ (m % n) * (finRotate n ^ n) ^ (m / n) := by
      rw [pow_add, pow_mul]
    _ = finRotate n ^ (m % n) := by rw [finRotate_pow_eq_one, one_pow, mul_one]

private lemma rotatePerm_mod {n : ℕ} (p : Equiv.Perm (Fin n)) (m : ℕ) :
    rotatePerm p m = rotatePerm p (m % n) := by
  simp [rotatePerm, finRotate_pow_mod]

private lemma rotatePerm_rotatePerm {n : ℕ} (p : Equiv.Perm (Fin n)) (m k : ℕ) :
    rotatePerm (rotatePerm p m) k = rotatePerm p (m + k) := by
  rw [rotatePerm, rotatePerm, rotatePerm, mul_assoc, ← pow_add]

private lemma rotatePerm_right_cancel {n : ℕ} (hn : 0 < n) (p : Equiv.Perm (Fin n)) {a b : ℕ}
    (h : rotatePerm p a = rotatePerm p b) : a % n = b % n := by
  have hpow : finRotate n ^ a = finRotate n ^ b := by
    have hinv : p.symm * p = 1 := by
      ext x
      simp
    have h1 : p.symm * rotatePerm p a = finRotate n ^ a := by
      rw [rotatePerm, ← mul_assoc, hinv, one_mul]
    have h2 : p.symm * rotatePerm p b = finRotate n ^ b := by
      rw [rotatePerm, ← mul_assoc, hinv, one_mul]
    rw [← h1, ← h2, h]
  have h0 := congrArg (fun s : Equiv.Perm (Fin n) => ((s ⟨0, hn⟩ : Fin n) : ℕ)) hpow
  simpa [finRotate_pow_val_rw] using h0

private lemma rotatePerm_injective_on_fin {n : ℕ} (hn : 0 < n)
    (p : Equiv.Perm (Fin n)) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : rotatePerm p a = rotatePerm p b) : a = b := by
  have hmod := rotatePerm_right_cancel hn p h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

private lemma sum_take_arrangedWord_rw {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (q : ℕ) (hq : q ≤ n) :
    ((List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1).take q).sum =
      wordWalk (arrangedWord x p) q := by
  induction q with
  | zero => simp [wordWalk]
  | succ q ih =>
      have hq' : q ≤ n := Nat.le_of_succ_le hq
      have hlt : q < n := Nat.lt_of_succ_le hq
      rw [List.take_add_one]
      have hget : (List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1)[q]? =
          some ((x (p ⟨q, hlt⟩) : ℤ) - 1) := by
        rw [List.getElem?_eq_getElem (by simpa using hlt)]
        simp
      rw [hget, Option.toList_some, List.sum_append, List.sum_singleton, ih hq']
      have hstep : wordWalk (arrangedWord x p) (q + 1) =
          wordWalk (arrangedWord x p) q + ((arrangedWord x p q : ℤ) - 1) := by
        simp [wordWalk, Finset.sum_range_succ]
        ring
      rw [hstep]
      simp [arrangedWord, hlt]

private lemma rotate_ofFn_eq_rw {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (m : ℕ) :
    (List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1).rotate m =
      List.ofFn fun i : Fin n => (x (rotatePerm p m i) : ℤ) - 1 := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    rw [List.getElem_rotate]
    simp only [List.length_ofFn, List.getElem_ofFn]
    have hkfin : k < n := by simpa using hk'
    have hn : 0 < n := by omega
    have hfin : ((finRotate n ^ m) ⟨k, hkfin⟩ : Fin n) =
        ⟨(k + m) % n, Nat.mod_lt _ hn⟩ := by
      apply Fin.ext
      simp [finRotate_pow_val_rw]
    simp only [rotatePerm, Equiv.Perm.mul_apply]
    rw [hfin]

private lemma isTreeExcursion_iff_isExcursionWord {n : ℕ} (x : Fin n → ℕ)
    (p : Equiv.Perm (Fin n)) :
    BGW.IsTreeExcursion (List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1) ↔
      IsExcursionWord n (arrangedWord x p) := by
  constructor
  · intro hT
    refine ⟨fun i hi => ?_, fun j hj => ?_, ?_⟩
    · simp [arrangedWord, Nat.not_lt.mpr hi]
    · rw [← sum_take_arrangedWord_rw x p j hj.le]
      exact hT.2.2 j (by simpa using hj)
    · have htake : (List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1).take n =
          List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1 := by
        apply List.take_of_length_le
        simp
      rw [← sum_take_arrangedWord_rw x p n le_rfl, htake]
      exact hT.2.1
  · intro hE
    refine ⟨?_, ?_, ?_⟩
    · intro a ha
      rw [List.mem_ofFn] at ha
      rcases ha with ⟨i, rfl⟩
      have : (0 : ℤ) ≤ (x (p i) : ℤ) := by exact_mod_cast Nat.zero_le (x (p i))
      omega
    · have htake : (List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1).take n =
          List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1 := by
        apply List.take_of_length_le
        simp
      rw [← htake, sum_take_arrangedWord_rw x p n le_rfl]
      exact hE.2.2
    · intro i hi
      rw [sum_take_arrangedWord_rw x p i (by simpa using hi.le)]
      exact hE.2.1 i (by simpa using hi)

private lemma arrangedList_sum {n : ℕ} (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n)
    (p : Equiv.Perm (Fin n)) :
    (List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1).sum = -1 := by
  calc
    (List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1).sum
        = ∑ i : Fin n, ((x (p i) : ℤ) - 1) := by simp [List.sum_ofFn]
    _ = (∑ i : Fin n, (x (p i) : ℤ)) - ∑ _i : Fin n, (1 : ℤ) := by
      rw [Finset.sum_sub_distrib]
    _ = (∑ i : Fin n, (x i : ℤ)) - (n : ℤ) := by
      rw [Equiv.sum_comp p (fun i : Fin n => (x i : ℤ))]
      simp
    _ = -1 := by
      have hcast : (∑ i : Fin n, (x i : ℤ)) + 1 = (n : ℤ) := by
        simpa using congrArg (fun k : ℕ => (k : ℤ)) hx
      omega

private lemma arrangedList_mem_bridgeWords {n : ℕ} (x : Fin n → ℕ)
    (hx : ∑ i, x i + 1 = n) (p : Equiv.Perm (Fin n)) :
    (List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1) ∈ BGW.bridgeWords n := by
  refine ⟨by simp, ?_, arrangedList_sum x hx p⟩
  intro a ha
  rw [List.mem_ofFn] at ha
  rcases ha with ⟨i, rfl⟩
  have : (0 : ℤ) ≤ (x (p i) : ℤ) := by exact_mod_cast Nat.zero_le (x (p i))
  omega

private lemma isTreeExcursion_rotate_minIndex {n : ℕ} (x : Fin n → ℕ)
    (hx : ∑ i, x i + 1 = n) (p : Equiv.Perm (Fin n)) :
    BGW.IsTreeExcursion
      ((List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1).rotate (minIndex x p)) := by
  have hX := arrangedList_mem_bridgeWords x hx p
  simpa [minIndex] using BGW.Skorokhod.isTreeExcursion_rotate_vervaatIndex hX

private lemma rotate_minIndex_isExcursionWord {n : ℕ} (x : Fin n → ℕ)
    (hx : ∑ i, x i + 1 = n) (p : Equiv.Perm (Fin n)) :
    IsExcursionWord n (arrangedWord x (rotatePerm p (minIndex x p))) := by
  have htree := isTreeExcursion_rotate_minIndex x hx p
  rw [rotate_ofFn_eq_rw x p (minIndex x p)] at htree
  exact (isTreeExcursion_iff_isExcursionWord x (rotatePerm p (minIndex x p))).mp htree

private lemma isTreeExcursion_rotate_mod_eq_zero {n : ℕ} {X : List ℤ}
    (hX : X ∈ BGW.bridgeWords n) (h0 : BGW.IsTreeExcursion X)
    {m : ℕ} (hm : BGW.IsTreeExcursion (X.rotate m)) : m % n = 0 := by
  have hlen : X.length = n := hX.1
  have hsum : X.sum = -1 := hX.2.2
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0n | hpos
    · have hlen0 : X.length = 0 := by simpa [h0n] using hlen
      have hnil : X = [] := List.length_eq_zero_iff.mp hlen0
      simp [hnil] at hsum
    · exact hpos
  obtain ⟨i, hiP, huniq⟩ := BGW.exists_unique_rotate_isTreeExcursion hX
  have hi0 : i = 0 := (huniq 0 ⟨hn, by simpa using h0⟩).symm
  have hrotmod : X.rotate (m % n) = X.rotate m := by
    rw [← hlen]
    exact List.rotate_mod X m
  have hrP : m % n < n ∧ BGW.IsTreeExcursion (X.rotate (m % n)) := by
    refine ⟨Nat.mod_lt _ hn, ?_⟩
    rw [hrotmod]
    exact hm
  have hEq : m % n = i := huniq (m % n) hrP
  rw [hEq, hi0]

private lemma rotatePerm_minIndex_fixed {n : ℕ} (x : Fin n → ℕ)
    (hx : ∑ i, x i + 1 = n) {q : Equiv.Perm (Fin n)}
    (hq : IsExcursionWord n (arrangedWord x q)) :
    rotatePerm q (minIndex x q) = q := by
  let X : List ℤ := List.ofFn fun i : Fin n => (x (q i) : ℤ) - 1
  have hX : X ∈ BGW.bridgeWords n := arrangedList_mem_bridgeWords x hx q
  have h0 : BGW.IsTreeExcursion X :=
    (isTreeExcursion_iff_isExcursionWord x q).mpr hq
  have hm : BGW.IsTreeExcursion (X.rotate (minIndex x q)) := by
    simpa [X] using isTreeExcursion_rotate_minIndex x hx q
  have hm0 : minIndex x q % n = 0 :=
    isTreeExcursion_rotate_mod_eq_zero hX h0 hm
  rw [rotatePerm_mod q (minIndex x q), hm0]
  simp [rotatePerm]

private lemma rotatePerm_minIndex_rotate {n : ℕ} (x : Fin n → ℕ)
    (hx : ∑ i, x i + 1 = n) {q : Equiv.Perm (Fin n)}
    (hq : IsExcursionWord n (arrangedWord x q)) (k : Fin n) :
    rotatePerm (rotatePerm q (k : ℕ)) (minIndex x (rotatePerm q (k : ℕ))) = q := by
  let p : Equiv.Perm (Fin n) := rotatePerm q (k : ℕ)
  let Xq : List ℤ := List.ofFn fun i : Fin n => (x (q i) : ℤ) - 1
  let Xp : List ℤ := List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1
  have hXq : Xq ∈ BGW.bridgeWords n := arrangedList_mem_bridgeWords x hx q
  have h0 : BGW.IsTreeExcursion Xq :=
    (isTreeExcursion_iff_isExcursionWord x q).mpr hq
  have hXp_eq : Xp = Xq.rotate (k : ℕ) := by
    dsimp [Xp, Xq, p]
    exact (rotate_ofFn_eq_rw x q (k : ℕ)).symm
  have hmXp : BGW.IsTreeExcursion (Xp.rotate (minIndex x p)) := by
    simpa [Xp] using isTreeExcursion_rotate_minIndex x hx p
  have hmXq : BGW.IsTreeExcursion (Xq.rotate ((k : ℕ) + minIndex x p)) := by
    rw [← List.rotate_rotate, ← hXp_eq]
    exact hmXp
  have hsum0 : ((k : ℕ) + minIndex x p) % n = 0 :=
    isTreeExcursion_rotate_mod_eq_zero hXq h0 hmXq
  calc
    rotatePerm (rotatePerm q (k : ℕ)) (minIndex x (rotatePerm q (k : ℕ)))
        = rotatePerm p (minIndex x p) := rfl
    _ = rotatePerm q ((k : ℕ) + minIndex x p) := rotatePerm_rotatePerm q (k : ℕ) (minIndex x p)
    _ = rotatePerm q (((k : ℕ) + minIndex x p) % n) := rotatePerm_mod q _
    _ = rotatePerm q 0 := by rw [hsum0]
    _ = q := by simp [rotatePerm]


private lemma sum_add_one_pos {n : ℕ} (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n) : 0 < n := by
  omega

private abbrev goodPerm {n : ℕ} (x : Fin n → ℕ) :=
  {q : Equiv.Perm (Fin n) // IsExcursionWord n (arrangedWord x q)}

private def toGood {n : ℕ} (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n)
    (p : Equiv.Perm (Fin n)) : goodPerm x :=
  ⟨rotatePerm p (minIndex x p), rotate_minIndex_isExcursionWord x hx p⟩

private def shiftFin {n : ℕ} (x : Fin n → ℕ) (hn : 0 < n)
    (p : Equiv.Perm (Fin n)) : Fin n :=
  ⟨(n - minIndex x p % n) % n, Nat.mod_lt _ hn⟩

private lemma shift_mod_zero {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (m + (n - m % n) % n) % n = 0 := by
  have hrlt : m % n < n := Nat.mod_lt m hn
  by_cases hm0 : m % n = 0
  · have h1 : (n - m % n) % n = 0 := by rw [hm0]; simp
    rw [h1, add_zero, hm0]
  · have hmod : (n - m % n) % n = n - m % n :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod, Nat.add_mod, Nat.mod_eq_of_lt (by omega : n - m % n < n)]
    have hsum : m % n + (n - m % n) = n := by omega
    rw [hsum, Nat.mod_self]

private lemma rotatePerm_toGood_shift {n : ℕ} (x : Fin n → ℕ)
    (hx : ∑ i, x i + 1 = n) (hn : 0 < n) (p : Equiv.Perm (Fin n)) :
    rotatePerm (toGood x hx p).1 (shiftFin x hn p : ℕ) = p := by
  have hsum0 := shift_mod_zero hn (minIndex x p)
  calc
    rotatePerm (toGood x hx p).1 (shiftFin x hn p : ℕ)
        = rotatePerm (rotatePerm p (minIndex x p)) ((n - minIndex x p % n) % n) := rfl
    _ = rotatePerm p (minIndex x p + (n - minIndex x p % n) % n) :=
      rotatePerm_rotatePerm p _ _
    _ = rotatePerm p ((minIndex x p + (n - minIndex x p % n) % n) % n) :=
      rotatePerm_mod p _
    _ = rotatePerm p 0 := by rw [hsum0]
    _ = p := by simp [rotatePerm]

private noncomputable def permGoodShiftEquiv {n : ℕ} (x : Fin n → ℕ)
    (hx : ∑ i, x i + 1 = n) (hn : 0 < n) :
    Equiv.Perm (Fin n) ≃ goodPerm x × Fin n where
  toFun p := (toGood x hx p, shiftFin x hn p)
  invFun qk := rotatePerm qk.1.1 (qk.2 : ℕ)
  left_inv p := rotatePerm_toGood_shift x hx hn p
  right_inv qk := by
    rcases qk with ⟨q, k⟩
    apply Prod.ext
    · apply Subtype.ext
      exact rotatePerm_minIndex_rotate x hx q.2 k
    · let p : Equiv.Perm (Fin n) := rotatePerm q.1 (k : ℕ)
      have hT : (toGood x hx p).1 = q.1 := rotatePerm_minIndex_rotate x hx q.2 k
      have hleft := rotatePerm_toGood_shift x hx hn p
      have hrot : rotatePerm q.1 (shiftFin x hn p : ℕ) = rotatePerm q.1 (k : ℕ) := by
        rw [hT] at hleft
        simpa [p] using hleft
      have hval : (shiftFin x hn p : ℕ) = (k : ℕ) :=
        rotatePerm_injective_on_fin hn q.1 (shiftFin x hn p).2 k.2 hrot
      exact Fin.ext hval

private noncomputable def wordRefl (n : ℕ) : (ℕ → ℕ) → ℕ → ℕ :=
  Classical.choose (exists_wordReflection n)

private lemma wordRefl_spec (n : ℕ) :
    ∀ k, IsExcursionWord n k →
      IsExcursionWord n (wordRefl n k) ∧ wordRefl n (wordRefl n k) = k ∧
        (∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, wordRefl n k i = k (σ i)) ∧
        ∀ c : ℕ → ℝ → ℝ, (∀ m h, c m (m - h) = c m h) → ∀ s t, s < n → t < n →
          ∑ i ∈ Finset.range n, c (wordRefl n k i)
            (residualGap (wordRefl n k) (n - 1 - s) (n - 1 - t) i) =
            ∑ i ∈ Finset.range n, c (k i) (residualGap k s t i) :=
  Classical.choose_spec (exists_wordReflection n)

private noncomputable def wordReflPerm {n : ℕ} (z : ℕ → ℕ) : Equiv.Perm (Fin n) := by
  classical
  exact if hz : IsExcursionWord n z then
    Classical.choose (wordRefl_spec n z hz).2.2.1
  else 1

private lemma wordReflPerm_spec {n : ℕ} {z : ℕ → ℕ} (hz : IsExcursionWord n z) :
    ∀ i : Fin n, wordRefl n z i = z (wordReflPerm z i) := by
  dsimp [wordReflPerm]
  rw [dite_eq_left hz]
  exact Classical.choose_spec (wordRefl_spec n z hz).2.2.1

private lemma wordRefl_arranged {n : ℕ} (x : Fin n → ℕ) {q : Equiv.Perm (Fin n)}
    (hq : IsExcursionWord n (arrangedWord x q)) :
    wordRefl n (arrangedWord x q) =
      arrangedWord x (q * wordReflPerm (arrangedWord x q)) := by
  funext i
  by_cases hi : i < n
  · let σ : Equiv.Perm (Fin n) := wordReflPerm (arrangedWord x q)
    change wordRefl n (arrangedWord x q) i = arrangedWord x (q * σ) i
    have hspec := wordReflPerm_spec (n := n) (z := arrangedWord x q) hq ⟨i, hi⟩
    have hRz : wordRefl n (arrangedWord x q) i = arrangedWord x q (σ ⟨i, hi⟩) := by
      simpa [σ] using hspec
    rw [hRz]
    simp [arrangedWord, hi, σ, Equiv.Perm.mul_apply]
  · have hz : IsExcursionWord n (wordRefl n (arrangedWord x q)) :=
      (wordRefl_spec n (arrangedWord x q) hq).1
    have hR0 : wordRefl n (arrangedWord x q) i = 0 :=
      hz.1 i (Nat.le_of_not_gt hi)
    rw [hR0]
    simp [arrangedWord, hi]

private noncomputable def goodRefl {n : ℕ} (x : Fin n → ℕ) (q : goodPerm x) : goodPerm x :=
  ⟨q.1 * wordReflPerm (arrangedWord x q.1), by
    rw [← wordRefl_arranged x q.2]
    exact (wordRefl_spec n (arrangedWord x q.1) q.2).1⟩

private lemma goodRefl_injective {n : ℕ} (x : Fin n → ℕ) :
    Function.Injective (goodRefl x) := by
  intro q1 q2 h
  have hperm : q1.1 * wordReflPerm (arrangedWord x q1.1) =
      q2.1 * wordReflPerm (arrangedWord x q2.1) := congrArg Subtype.val h
  have hword : wordRefl n (arrangedWord x q1.1) =
      wordRefl n (arrangedWord x q2.1) := by
    rw [wordRefl_arranged x q1.2, wordRefl_arranged x q2.2, hperm]
  have hz : arrangedWord x q1.1 = arrangedWord x q2.1 := by
    have h1 := (wordRefl_spec n (arrangedWord x q1.1) q1.2).2.1
    have h2 := (wordRefl_spec n (arrangedWord x q2.1) q2.2).2.1
    calc
      arrangedWord x q1.1 = wordRefl n (wordRefl n (arrangedWord x q1.1)) := h1.symm
      _ = wordRefl n (wordRefl n (arrangedWord x q2.1)) := by rw [hword]
      _ = arrangedWord x q2.1 := h2
  rw [hz] at hperm
  exact Subtype.ext (mul_right_cancel hperm)

private noncomputable def goodEquiv {n : ℕ} (x : Fin n → ℕ) : goodPerm x ≃ goodPerm x :=
  Equiv.ofBijective (goodRefl x)
    (Finite.injective_iff_bijective.mp (goodRefl_injective x))

private noncomputable def wordReflTheta {n : ℕ} (x : Fin n → ℕ)
    (hx : ∑ i, x i + 1 = n) :
    Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
  let hn := sum_add_one_pos x hx
  (permGoodShiftEquiv x hx hn).trans
    ((Equiv.prodCongr (goodEquiv x) (Equiv.refl (Fin n))).trans
      (permGoodShiftEquiv x hx hn).symm)

private lemma wordReflTheta_word {n : ℕ} (x : Fin n → ℕ)
    (hx : ∑ i, x i + 1 = n) (p : Equiv.Perm (Fin n)) :
    arrangedWord x
        (rotatePerm (wordReflTheta x hx p) (minIndex x (wordReflTheta x hx p))) =
      wordRefl n (arrangedWord x (rotatePerm p (minIndex x p))) := by
  let hn := sum_add_one_pos x hx
  let q : goodPerm x := toGood x hx p
  let k : Fin n := shiftFin x hn p
  have htheta : wordReflTheta x hx p = rotatePerm (goodEquiv x q).1 (k : ℕ) := by
    rfl
  have hTtheta : rotatePerm (wordReflTheta x hx p) (minIndex x (wordReflTheta x hx p))
      = (goodEquiv x q).1 := by
    rw [htheta]
    exact rotatePerm_minIndex_rotate x hx (goodEquiv x q).2 k
  calc
    arrangedWord x
        (rotatePerm (wordReflTheta x hx p) (minIndex x (wordReflTheta x hx p)))
        = arrangedWord x (goodEquiv x q).1 := by rw [hTtheta]
    _ = arrangedWord x (q.1 * wordReflPerm (arrangedWord x q.1)) := by rfl
    _ = wordRefl n (arrangedWord x q.1) := (wordRefl_arranged x q.2).symm
    _ = wordRefl n (arrangedWord x (rotatePerm p (minIndex x p))) := rfl

/-- For a uniform arrangement of the degrees `x` read from its first minimum, the contributions of the cycles to the
distances between given positions have the same joint law as for the reflected positions. -/
theorem map_rotatedWord_costs_reflect {n : ℕ} (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n) {κ : Type*} {q : ℕ}
    (c : κ → ℕ → ℝ → ℝ) (hc : ∀ a m h, c a m (m - h) = c a m h) (s t : Fin q → ℕ) (hs : ∀ j, s j < n)
    (ht : ∀ j, t j < n) :
    (uniformOn (univ : Set (Equiv.Perm (Fin n)))).map (fun p (a : κ) (j : Fin q) =>
        ∑ i ∈ Finset.range n, c a (rotatedWord minIndex (x, p) i)
          (residualGap (rotatedWord minIndex (x, p)) (n - 1 - s j) (n - 1 - t j) i)) =
      (uniformOn (univ : Set (Equiv.Perm (Fin n)))).map (fun p (a : κ) (j : Fin q) =>
        ∑ i ∈ Finset.range n, c a (rotatedWord minIndex (x, p) i)
          (residualGap (rotatedWord minIndex (x, p)) (s j) (t j) i)) := by
  classical
  let μ : Measure (Equiv.Perm (Fin n)) :=
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
  let Θ : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := wordReflTheta x hx
  let F : Equiv.Perm (Fin n) → (κ → Fin q → ℝ) := fun p a j =>
    ∑ i ∈ Finset.range n, c a (rotatedWord minIndex (x, p) i)
      (residualGap (rotatedWord minIndex (x, p)) (n - 1 - s j) (n - 1 - t j) i)
  let G : Equiv.Perm (Fin n) → (κ → Fin q → ℝ) := fun p a j =>
    ∑ i ∈ Finset.range n, c a (rotatedWord minIndex (x, p) i)
      (residualGap (rotatedWord minIndex (x, p)) (s j) (t j) i)
  have hFG : G = F ∘ Θ := by
    funext p a j
    have hw : rotatedWord minIndex (x, Θ p) =
        wordRefl n (rotatedWord minIndex (x, p)) := by
      simpa [rotatedWord, Θ] using wordReflTheta_word x hx p
    have hwp : IsExcursionWord n (rotatedWord minIndex (x, p)) := by
      simpa [rotatedWord] using rotate_minIndex_isExcursionWord x hx p
    dsimp [G, F, Function.comp_apply]
    rw [hw]
    exact ((wordRefl_spec n (rotatedWord minIndex (x, p)) hwp).2.2.2 (c a) (hc a)
      (s j) (t j) (hs j) (ht j)).symm
  have hmapTheta : μ.map Θ = μ := by
    apply Measure.ext
    intro S hS
    rw [Measure.map_apply (measurable_of_finite Θ) hS]
    change uniformOn (univ : Set (Equiv.Perm (Fin n))) (Θ ⁻¹' S) =
      uniformOn (univ : Set (Equiv.Perm (Fin n))) S
    exact uniformOn_preimage_bijection Θ S
  have hmap : μ.map G = μ.map F := by
    calc
      μ.map G = μ.map (F ∘ Θ) := by rw [hFG]
      _ = (μ.map Θ).map F :=
        (Measure.map_map (measurable_of_finite F) (measurable_of_finite Θ)).symm
      _ = μ.map F := by rw [hmapTheta]
  change μ.map F = μ.map G
  exact hmap.symm

end LevyMaps
