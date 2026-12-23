module

public import LevyMaps.Proofs.Theorem12.RotatedCosts
public import LevyMaps.Proofs.Theorem12.WordPath
public import BGW.Skorokhod.VervaatStep

/-!
# The Vervaat transform of the path of an arranged word
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open BGW.Skorokhod

private lemma finRotate_val_vervaat {n : ℕ} (i : Fin n) :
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

private lemma finRotate_pow_val_vervaat (n m : ℕ) (i : Fin n) :
    ((finRotate n ^ m) i : ℕ) = ((i : ℕ) + m) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val_vervaat, ih]
      rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma sum_take_arrangedWord {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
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

private lemma wordPath_eq_stepPath {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) {r : ℝ} :
    wordPath n r (arrangedWord x p) =
      stepPath (List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1) r := by
  apply BGW.Skorokhod.ext
  intro t
  change (wordWalk (arrangedWord x p) ⌊(n : ℝ) * (t : ℝ)⌋₊ : ℝ) / r =
    (((List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1).take
      ⌊((List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1).length : ℝ) * (t : ℝ)⌋₊).sum : ℝ) / r
  have hlen : (List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1).length = n := by simp
  rw [hlen]
  have hq : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n :=
    Nat.floor_le_of_le (by
      simpa using mul_le_of_le_one_right (Nat.cast_nonneg n) t.2.2)
  rw [sum_take_arrangedWord x p _ hq]

private lemma rotate_ofFn_eq {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (m : ℕ) :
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
      simp [finRotate_pow_val_vervaat]
    simp only [rotatePerm, Equiv.Perm.mul_apply]
    rw [hfin]

/-- The first time at which the walk of the arrangement `p` of the degrees `x` attains its minimum. -/
def minIndex {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : ℕ :=
  vervaatIndex (List.ofFn fun i => (x (p i) : ℤ) - 1)

/-- The Vervaat transform of the rescaled path of an arrangement is the rescaled path of the arrangement
read from its first minimum. -/
theorem vervaatD_wordPath {n : ℕ} (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n) (p : Equiv.Perm (Fin n)) {r : ℝ}
    (hr : 0 < r) :
    vervaatD (wordPath n r (arrangedWord x p)) =
      wordPath n r (arrangedWord x (rotatePerm p (minIndex x p))) := by
  let X : List ℤ := List.ofFn fun i : Fin n => (x (p i) : ℤ) - 1
  let m : ℕ := vervaatIndex X
  have hlen : X.length = n := by simp [X]
  have hsum : X.sum = -1 := by
    calc
      X.sum = ∑ i : Fin n, ((x (p i) : ℤ) - 1) := by simp [X, List.sum_ofFn]
      _ = (∑ i : Fin n, (x (p i) : ℤ)) - ∑ _i : Fin n, (1 : ℤ) := by
        rw [Finset.sum_sub_distrib]
      _ = (∑ i : Fin n, (x i : ℤ)) - (n : ℤ) := by
        rw [Equiv.sum_comp p (fun i : Fin n => (x i : ℤ))]
        simp
      _ = -1 := by
        have hcast : (∑ i : Fin n, (x i : ℤ)) + 1 = (n : ℤ) := by
          simpa using congrArg (fun k : ℕ => (k : ℤ)) hx
        omega
  have hn : 1 ≤ n := by omega
  have hX : ∃ j, 1 ≤ j ∧ j ≤ X.length ∧ (X.take j).sum < 0 := by
    refine ⟨n, hn, by omega, ?_⟩
    rw [← hlen, List.take_length]
    omega
  have hm : m = minIndex x p := rfl
  calc
    vervaatD (wordPath n r (arrangedWord x p))
        = vervaatD (stepPath X r) := by
          rw [wordPath_eq_stepPath]
    _ = stepPath (X.rotate m) r := by
          rw [show m = vervaatIndex X from rfl]
          exact vervaatD_stepPath hX hr
    _ = wordPath n r (arrangedWord x (rotatePerm p m)) := by
          rw [show X.rotate m = List.ofFn fun i : Fin n => (x (rotatePerm p m i) : ℤ) - 1 from
            rotate_ofFn_eq x p m]
          rw [← wordPath_eq_stepPath]
    _ = wordPath n r (arrangedWord x (rotatePerm p (minIndex x p))) := by
          rw [hm]

end LevyMaps
