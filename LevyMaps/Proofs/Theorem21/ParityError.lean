module

public import LevyMaps.Proofs.Theorem21.SmallDegrees

/-!
# The parity error between two positions
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical


private lemma finRotate_val {n : ℕ} (i : Fin n) :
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

private lemma finRotate_pow_val (n m : ℕ) (i : Fin n) :
    ((finRotate n ^ m) i : ℕ) = ((i : ℕ) + m) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val, ih]
      rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma rotVal_modEq {n u : ℕ} (hu : u ≤ n) (i : Fin n) :
    (rotVal n u hu i : ℕ) + ((i : ℕ) + 1) ≡ u [MOD n] := by
  have hin : (i : ℕ) < n := i.isLt
  rw [rotVal_val]
  by_cases h : (i : ℕ) < u
  · simp only [h, ite_true]
    have hsum : u - 1 - (i : ℕ) + ((i : ℕ) + 1) = u := by omega
    rw [hsum]
  · simp only [h, ite_false]
    have hsum : n + u - 1 - (i : ℕ) + ((i : ℕ) + 1) = n + u := by omega
    rw [hsum]
    show (n + u) % n = u % n
    rw [Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]

private lemma rotVal_shift {n : ℕ} (hn : 0 < n) {u : ℕ} (hu : u ≤ n) (m : ℕ) (i : Fin n) :
    (finRotate n ^ m) (rotVal n u hu i) =
      rotVal n ((u + m) % n) (le_of_lt (Nat.mod_lt _ hn)) i := by
  apply Fin.ext
  set u' := (u + m) % n with hu'
  have hu'le : u' ≤ n := le_of_lt (Nat.mod_lt _ hn)
  have h1 : (rotVal n u hu i : ℕ) + ((i : ℕ) + 1) ≡ u [MOD n] := rotVal_modEq hu i
  have h2 : (rotVal n u' hu'le i : ℕ) + ((i : ℕ) + 1) ≡ u' [MOD n] := rotVal_modEq hu'le i
  have h3 : u' ≡ u + m [MOD n] := by
    simpa [hu'] using Nat.mod_modEq (u + m) n
  have hL : ((finRotate n ^ m) (rotVal n u hu i) : ℕ) =
      ((rotVal n u hu i : ℕ) + m) % n := finRotate_pow_val n m _
  have hcong : ((finRotate n ^ m) (rotVal n u hu i) : ℕ) + ((i : ℕ) + 1) ≡ u' [MOD n] := by
    rw [hL]
    calc
      (((rotVal n u hu i : ℕ) + m) % n) + ((i : ℕ) + 1)
          ≡ ((rotVal n u hu i : ℕ) + m) + ((i : ℕ) + 1) [MOD n] :=
            (Nat.mod_modEq _ n).add_right _
      _ = ((rotVal n u hu i : ℕ) + ((i : ℕ) + 1)) + m := by ac_rfl
      _ ≡ u + m [MOD n] := h1.add_right m
      _ ≡ u' [MOD n] := h3.symm
  have hcancel :
      ((finRotate n ^ m) (rotVal n u hu i) : ℕ) ≡ (rotVal n u' hu'le i : ℕ) [MOD n] :=
    Nat.ModEq.add_right_cancel' ((i : ℕ) + 1) (hcong.trans h2.symm)
  exact Nat.ModEq.eq_of_lt_of_lt hcancel
    ((finRotate n ^ m) (rotVal n u hu i)).isLt (rotVal n u' hu'le i).isLt

private lemma reversePerm_congr {n : ℕ} {p : Equiv.Perm (Fin n)} {u v : ℕ} (h : u = v)
    (hu : u ≤ n) (hv : v ≤ n) :
    reversePerm n u hu p = reversePerm n v hv p := by
  subst h
  rfl

private lemma reversePerm_rotate {n : ℕ} (p : Equiv.Perm (Fin n)) (m u : ℕ) (hu : u ≤ n)
    (hn : 0 < n) :
    reversePerm n u hu (rotatePerm p m) =
      reversePerm n ((u + m) % n) (le_of_lt (Nat.mod_lt _ hn)) p := by
  apply Equiv.ext
  intro i
  change p ((finRotate n ^ m) (rotVal n u hu i)) =
    p (rotVal n ((u + m) % n) (le_of_lt (Nat.mod_lt _ hn)) i)
  rw [rotVal_shift hn hu m i]

private lemma uniformOn_fst_eq {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (hβ : Nonempty β) (S : Set α) :
    uniformOn (univ : Set (α × β)) {w | w.1 ∈ S} = uniformOn (univ : Set α) S := by
  classical
  let A : Finset α := Finset.univ.filter fun a => a ∈ S
  let B : Finset (α × β) := Finset.univ.filter fun w => w.1 ∈ S
  have hL : ({w : α × β | w.1 ∈ S} : Set (α × β)) = (B : Set (α × β)) := by
    ext w; simp [B]
  have hR : S = (A : Set α) := by
    ext a; simp [A]
  have hUα : (univ : Set (α × β)) = ((Finset.univ : Finset (α × β)) : Set (α × β)) := by simp
  have hU : (univ : Set α) = ((Finset.univ : Finset α) : Set α) := by simp
  rw [hL, hUα, hR, hU, uniformOn_apply_finset, uniformOn_apply_finset]
  simp only [Finset.univ_inter, Finset.card_univ]
  have hcard : B.card = A.card * Fintype.card β := by
    have hprod : B = A.product (Finset.univ : Finset β) := by
      ext w; simp [A, B]
    rw [hprod]
    simp [Finset.card_product]
  rw [hcard, Fintype.card_prod]
  simp only [Nat.cast_mul]
  have hcard_pos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr hβ
  have hc : (Fintype.card β : ENNReal) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hcard_pos)
  have hct : (Fintype.card β : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.mul_div_mul_right _ _ hc hct

private def shiftEquiv {n : ℕ} (q : Equiv.Perm (Fin n) → ℕ) (hn : 0 < n) :
    Equiv.Perm (Fin n) × Fin n ≃ Equiv.Perm (Fin n) × Fin n :=
  letI : NeZero n := ⟨Nat.ne_of_gt hn⟩
  { toFun := fun w => (w.1, w.2 + (⟨q w.1 % n, Nat.mod_lt _ hn⟩ : Fin n))
    invFun := fun w => (w.1, w.2 - (⟨q w.1 % n, Nat.mod_lt _ hn⟩ : Fin n))
    left_inv := by
      intro w
      apply Prod.ext
      · rfl
      · simp
    right_inv := by
      intro w
      apply Prod.ext
      · rfl
      · simp }

private lemma shiftEquiv_val {n : ℕ} (q : Equiv.Perm (Fin n) → ℕ) (hn : 0 < n)
    (w : Equiv.Perm (Fin n) × Fin n) :
    ((shiftEquiv q hn w).2 : ℕ) = ((w.2 : ℕ) + q w.1) % n := by
  change ((((w.2 + (⟨q w.1 % n, Nat.mod_lt _ hn⟩ : Fin n)) : Fin n) : ℕ)) =
    ((w.2 : ℕ) + q w.1) % n
  rw [Fin.val_add]
  simp [Nat.add_mod_mod]

private def reverseFiberEquiv (n : ℕ) :
    Equiv.Perm (Fin n) × Fin n ≃ Equiv.Perm (Fin n) × Fin n where
  toFun w := (reversePerm n (w.2 : ℕ) (le_of_lt w.2.isLt) w.1, w.2)
  invFun w := (reversePerm n (w.2 : ℕ) (le_of_lt w.2.isLt) w.1, w.2)
  left_inv w := by
    apply Prod.ext
    · exact (reversePermEquiv n (w.2 : ℕ) (le_of_lt w.2.isLt)).left_inv w.1
    · rfl
  right_inv w := by
    apply Prod.ext
    · exact (reversePermEquiv n (w.2 : ℕ) (le_of_lt w.2.isLt)).right_inv w.1
    · rfl

private def rotateReverseEquiv {n : ℕ} (q : Equiv.Perm (Fin n) → ℕ) (hn : 0 < n) :
    Equiv.Perm (Fin n) × Fin n ≃ Equiv.Perm (Fin n) × Fin n :=
  (shiftEquiv q hn).trans (reverseFiberEquiv n)

private lemma rotateReverseEquiv_fst {n : ℕ} (q : Equiv.Perm (Fin n) → ℕ) (hn : 0 < n)
    (w : Equiv.Perm (Fin n) × Fin n) :
    (rotateReverseEquiv q hn w).1 =
      reversePerm n (w.2 : ℕ) (le_of_lt w.2.isLt) (rotatePerm w.1 (q w.1)) := by
  have hval : ((shiftEquiv q hn w).2 : ℕ) = ((w.2 : ℕ) + q w.1) % n :=
    shiftEquiv_val q hn w
  change reversePerm n ((shiftEquiv q hn w).2 : ℕ)
      (le_of_lt (shiftEquiv q hn w).2.isLt) w.1 =
    reversePerm n (w.2 : ℕ) (le_of_lt w.2.isLt) (rotatePerm w.1 (q w.1))
  rw [reversePerm_rotate (p := w.1) (m := q w.1) (u := (w.2 : ℕ))
    (hu := le_of_lt w.2.isLt) hn]
  exact reversePerm_congr hval _ _

private def tripleEquivS {n : ℕ} (q : Equiv.Perm (Fin n) → ℕ) (hn : 0 < n) :
    Equiv.Perm (Fin n) × Fin n × Fin n ≃ Equiv.Perm (Fin n) × Fin n × Fin n :=
  (Equiv.prodAssoc (Equiv.Perm (Fin n)) (Fin n) (Fin n)).symm.trans
    (((rotateReverseEquiv q hn).prodCongr (Equiv.refl (Fin n))).trans
      (Equiv.prodAssoc (Equiv.Perm (Fin n)) (Fin n) (Fin n)))

private def swapFinTriple (n : ℕ) :
    Equiv.Perm (Fin n) × Fin n × Fin n ≃ Equiv.Perm (Fin n) × Fin n × Fin n :=
  (Equiv.refl (Equiv.Perm (Fin n))).prodCongr (Equiv.prodComm (Fin n) (Fin n))

private def tripleEquivT {n : ℕ} (q : Equiv.Perm (Fin n) → ℕ) (hn : 0 < n) :
    Equiv.Perm (Fin n) × Fin n × Fin n ≃ Equiv.Perm (Fin n) × Fin n × Fin n :=
  (swapFinTriple n).trans ((tripleEquivS q hn).trans (swapFinTriple n))

private lemma tripleEquivS_fst {n : ℕ} (q : Equiv.Perm (Fin n) → ℕ) (hn : 0 < n)
    (w : Equiv.Perm (Fin n) × Fin n × Fin n) :
    (tripleEquivS q hn w).1 = (rotateReverseEquiv q hn (w.1, w.2.1)).1 := by
  simp [tripleEquivS]

private lemma tripleEquivT_fst {n : ℕ} (q : Equiv.Perm (Fin n) → ℕ) (hn : 0 < n)
    (w : Equiv.Perm (Fin n) × Fin n × Fin n) :
    (tripleEquivT q hn w).1 = (rotateReverseEquiv q hn (w.1, w.2.2)).1 := by
  simp [tripleEquivT, swapFinTriple, tripleEquivS]

private lemma uniformOn_rotate_le_of_bad {n : ℕ}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (q : Equiv.Perm (Fin n) → ℕ) (hn : 0 < n) (Bad : Set (Equiv.Perm (Fin n)))
    (S : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
    (hS : ∀ w, w ∈ S →
      reversePerm n (w.2.1 : ℕ) (le_of_lt w.2.1.isLt) (rotatePerm w.1 (q w.1)) ∈ Bad ∨
      reversePerm n (w.2.2 : ℕ) (le_of_lt w.2.2.isLt) (rotatePerm w.1 (q w.1)) ∈ Bad) :
    uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n)) S ≤
      2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) Bad := by
  classical
  let α := Equiv.Perm (Fin n)
  let A₁ : Set (α × Fin n × Fin n) :=
    {w | reversePerm n (w.2.1 : ℕ) (le_of_lt w.2.1.isLt) (rotatePerm w.1 (q w.1)) ∈ Bad}
  let A₂ : Set (α × Fin n × Fin n) :=
    {w | reversePerm n (w.2.2 : ℕ) (le_of_lt w.2.2.isLt) (rotatePerm w.1 (q w.1)) ∈ Bad}
  have hβ : Nonempty (Fin n × Fin n) := ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩
  have hA₁ : uniformOn (univ : Set (α × Fin n × Fin n)) A₁ =
      uniformOn (univ : Set α) Bad := by
    let S₁ : Set (α × Fin n × Fin n) := {w | w.1 ∈ Bad}
    have hpre : A₁ = (tripleEquivS q hn) ⁻¹' S₁ := by
      ext w
      change reversePerm n (w.2.1 : ℕ) (le_of_lt w.2.1.isLt) (rotatePerm w.1 (q w.1)) ∈ Bad ↔
        (tripleEquivS q hn w).1 ∈ Bad
      rw [tripleEquivS_fst, rotateReverseEquiv_fst]
    rw [hpre, uniformOn_preimage_bijection (tripleEquivS q hn) S₁]
    exact uniformOn_fst_eq (α := α) (β := Fin n × Fin n) hβ Bad
  have hA₂ : uniformOn (univ : Set (α × Fin n × Fin n)) A₂ =
      uniformOn (univ : Set α) Bad := by
    let S₁ : Set (α × Fin n × Fin n) := {w | w.1 ∈ Bad}
    have hpre : A₂ = (tripleEquivT q hn) ⁻¹' S₁ := by
      ext w
      change reversePerm n (w.2.2 : ℕ) (le_of_lt w.2.2.isLt) (rotatePerm w.1 (q w.1)) ∈ Bad ↔
        (tripleEquivT q hn w).1 ∈ Bad
      rw [tripleEquivT_fst, rotateReverseEquiv_fst]
    rw [hpre, uniformOn_preimage_bijection (tripleEquivT q hn) S₁]
    exact uniformOn_fst_eq (α := α) (β := Fin n × Fin n) hβ Bad
  have hsub : S ⊆ A₁ ∪ A₂ := fun w hw => hS w hw
  calc
    uniformOn (univ : Set (α × Fin n × Fin n)) S ≤
        uniformOn (univ : Set (α × Fin n × Fin n)) (A₁ ∪ A₂) := measure_mono hsub
    _ ≤ uniformOn (univ : Set (α × Fin n × Fin n)) A₁ +
        uniformOn (univ : Set (α × Fin n × Fin n)) A₂ := measure_union_le _ _
    _ = uniformOn (univ : Set α) Bad + uniformOn (univ : Set α) Bad := by rw [hA₁, hA₂]
    _ = 2 * uniformOn (univ : Set α) Bad := (two_mul _).symm

private def recordDepth : ℕ → List ℕ → ℕ
  | d, [] => d
  | d, k :: x => if d < k then recordDepth 0 x else recordDepth (d + 1 - k) x

private lemma recordRanks_append (d : ℕ) (a b : List ℕ) :
    recordRanks d (a ++ b) = recordRanks d a ++ recordRanks (recordDepth d a) b := by
  induction a generalizing d with
  | nil => rfl
  | cons k a ih =>
      by_cases h : d < k
      · have hrec : recordRanks d (k :: a) = (k, k - 1 - d) :: recordRanks 0 a := by
          rw [recordRanks, ite_eq_left h]
        have hdep : recordDepth d (k :: a) = recordDepth 0 a := by
          simp [recordDepth, h]
        calc
          recordRanks d ((k :: a) ++ b) = recordRanks d (k :: (a ++ b)) := by
            rw [List.cons_append]
          _ = (k, k - 1 - d) :: recordRanks 0 (a ++ b) := by
            rw [recordRanks, ite_eq_left h]
          _ = (k, k - 1 - d) :: (recordRanks 0 a ++ recordRanks (recordDepth 0 a) b) := by
            rw [ih 0]
          _ = ((k, k - 1 - d) :: recordRanks 0 a) ++ recordRanks (recordDepth 0 a) b := by
            rw [List.cons_append]
          _ = recordRanks d (k :: a) ++ recordRanks (recordDepth d (k :: a)) b := by
            rw [hrec, hdep]
      · have hrec : recordRanks d (k :: a) = recordRanks (d + 1 - k) a := by
          rw [recordRanks, ite_eq_right h]
        have hdep : recordDepth d (k :: a) = recordDepth (d + 1 - k) a := by
          simp [recordDepth, h]
        calc
          recordRanks d ((k :: a) ++ b) = recordRanks d (k :: (a ++ b)) := by
            rw [List.cons_append]
          _ = recordRanks (d + 1 - k) (a ++ b) := by
            rw [recordRanks, ite_eq_right h]
          _ = recordRanks (d + 1 - k) a ++ recordRanks (recordDepth (d + 1 - k) a) b := by
            rw [ih (d + 1 - k)]
          _ = recordRanks d (k :: a) ++ recordRanks (recordDepth d (k :: a)) b := by
            rw [hrec, hdep]


private lemma list_ofFn_rotate_take {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    {u : ℕ} (hu : u ≤ n) :
    (List.ofFn fun i : Fin n => x (reversePerm n u hu p i)).take u =
      (List.range u).reverse.map (arrangedWord x p) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hu]
  · intro i hi₁ hi₂
    have hi₂' : i < u := by simpa using hi₂
    have hin : i < n := lt_of_lt_of_le hi₂' hu
    have hi₁n : i < (List.ofFn fun i : Fin n => x (reversePerm n u hu p i)).length := by
      simpa using hin
    rw [List.getElem_take]
    rw [List.getElem_ofFn (h := hi₁n)]
    simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
    have hval : u - 1 - i < n := by omega
    simp only [arrangedWord, hval, ↓reduceDIte]
    congr 1
    apply Fin.ext
    simp [reversePerm, rotVal, hi₂']

private lemma range_reverse_split {u v : ℕ} (hv : v ≤ u) :
    (List.range u).reverse =
      ((List.range (u - v)).reverse.map (fun i => i + v)) ++ (List.range v).reverse := by
  apply List.ext_getElem
  · simp [Nat.sub_add_cancel hv]
  · intro i hi₁ hi₂
    have hiu : i < u := by simpa using hi₁
    have hlen : ((List.range (u - v)).reverse.map (fun i => i + v)).length = u - v := by simp
    simp only [List.getElem_append, List.getElem_map, List.getElem_reverse, List.length_range,
      List.getElem_range, hlen]
    split_ifs with h
    · omega
    · omega

private abbrev isAncestor (k : ℕ → ℕ) (u i : ℕ) : Prop :=
  1 ≤ k i ∧ wordWalk k i ≤ wordInf k (i + 1) u

private abbrev isAncestorB (k : ℕ → ℕ) (u i : ℕ) : Bool :=
  decide (1 ≤ k i) && decide (wordWalk k i ≤ wordInf k (i + 1) u)

private lemma mem_take_of_mem {α : Type*} {l : List α} {b : ℕ} {a : α}
    (h : a ∈ l.take b) : a ∈ l := by
  induction l generalizing b with
  | nil => simp at h
  | cons x xs ih =>
      cases b with
      | zero => simp at h
      | succ b =>
          rw [List.take_succ_cons] at h
          rcases List.mem_cons.mp h with rfl | h'
          · simp
          · exact List.mem_cons_of_mem _ (ih h')

private lemma exists_take_eq_ancestors {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    {u v : ℕ} (hu : u ≤ n) (hv : v ≤ u) :
    ∃ b : ℕ,
      (arrangedRecords x (reversePerm n u hu p)).take b =
        (((List.range (u - v)).reverse.map (fun i => i + v)).filter
          (fun i => isAncestorB (arrangedWord x p) u i)).map
          (fun i => (arrangedWord x p i, wordResidual (arrangedWord x p) i u)) := by
  classical
  let k := arrangedWord x p
  let rp := reversePerm n u hu p
  let pref := (List.range u).reverse.map k
  let word := List.ofFn fun i : Fin n => x (rp i)
  let Q : ℕ → ℕ × ℕ := fun i => (k i, wordResidual k i u)
  let Ahi := (List.range (u - v)).reverse.map (fun i => i + v)
  let Rv := (Ahi.filter (fun i => isAncestorB k u i)).map Q
  have htake : word.take u = pref := list_ofFn_rotate_take x p hu
  have hword : word = pref ++ word.drop u := by
    calc
      word = word.take u ++ word.drop u := (List.take_append_drop u word).symm
      _ = pref ++ word.drop u := by rw [htake]
  have hrecword : recordRanks 0 word =
      recordRanks 0 pref ++ recordRanks (recordDepth 0 pref) (word.drop u) := by
    conv_lhs => rw [hword]
    rw [recordRanks_append]
  have hpref : recordRanks 0 pref =
      (((List.range u).reverse.filter (fun i => isAncestorB k u i)).map Q) := by
    simpa [pref, k, Q, isAncestorB] using recordRanks_reverse_eq k u
  have hsplit := range_reverse_split hv
  have hrecpref : recordRanks 0 pref = Rv ++
      (((List.range v).reverse.filter (fun i => isAncestorB k u i)).map Q) := by
    rw [hpref, hsplit, List.filter_append, List.map_append]
  have hL : arrangedRecords x rp = Rv ++
      ((((List.range v).reverse.filter (fun i => isAncestorB k u i)).map Q) ++
        recordRanks (recordDepth 0 pref) (word.drop u)) := by
    unfold arrangedRecords
    change recordRanks 0 word = _
    rw [hrecword, hrecpref, List.append_assoc]
  refine ⟨Rv.length, ?_⟩
  rw [hL, List.take_left]

private def ancestorSum {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (B : ℕ) (c : ℕ × ℕ → ℝ) (u v : ℕ) : ℝ :=
  ∑ i ∈ (Finset.Ico v u).filter
    (fun i => arrangedWord x p i ≤ B ∧ isAncestor (arrangedWord x p) u i),
    c (arrangedWord x p i, wordResidual (arrangedWord x p) i u)

private lemma sum_filter_map_filter {α : Type*} (l : List α) (P : α → Bool)
    (Q : α → ℕ × ℕ) (R : ℕ × ℕ → Bool) (c : ℕ × ℕ → ℝ) :
    (((((l.filter P).map Q).filter R)).map c).sum =
      ((l.filter fun i => P i && R (Q i)).map fun i => c (Q i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases hP : P a <;> cases hR : R (Q a) <;>
        simp [hP, hR, ih]

private lemma filter_map_comm (l : List ℕ) (f : ℕ → ℕ) (P : ℕ → Bool)
    (g : ℕ → ℝ) :
    ((((l.map f).filter P)).map g).sum =
      ((l.filter fun r => P (f r)).map fun r => g (f r)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases hP : P (f a) <;>
        simp [List.map_cons, hP, ih]

private lemma sum_filter_map_ite (l : List ℕ) (P : ℕ → Bool)
    (g : ℕ → ℝ) :
    ((l.filter P).map g).sum = (l.map fun i => if P i then g i else 0).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      cases hP : P a <;> simp [List.map_cons, List.sum_cons, hP, ih]

private lemma isAncestorB_eq_true {k : ℕ → ℕ} {u i : ℕ} :
    isAncestorB k u i = true ↔ isAncestor k u i := by
  simp [isAncestorB, isAncestor]

private lemma sum_range_map_eq_finset (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [Finset.sum_range_succ]

private lemma sum_reverse_map_eq_finset (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).reverse.map f).sum = ∑ i ∈ Finset.range n, f i := by
  rw [List.map_reverse, List.sum_reverse, sum_range_map_eq_finset]

private lemma windowSum_eq_ancestorSum {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    {u v B : ℕ} (c : ℕ × ℕ → ℝ) (hu : u ≤ n) (hv : v ≤ u) {b : ℕ}
    (hb : (arrangedRecords x (reversePerm n u hu p)).take b =
      (((List.range (u - v)).reverse.map (fun i => i + v)).filter
        (fun i => isAncestorB (arrangedWord x p) u i)).map
        (fun i => (arrangedWord x p i, wordResidual (arrangedWord x p) i u))) :
    windowSum B c (arrangedRecords x (reversePerm n u hu p)) 0 b =
      ancestorSum x p B c u v := by
  classical
  let k := arrangedWord x p
  let l0 := (List.range (u - v)).reverse.map (fun i => i + v)
  let Q : ℕ → ℕ × ℕ := fun i => (k i, wordResidual k i u)
  have hb' : (arrangedRecords x (reversePerm n u hu p)).take b =
      (l0.filter (fun i => isAncestorB k u i)).map Q := by
    simpa [l0, Q, k] using hb
  unfold windowSum
  rw [List.drop_zero, hb']
  rw [sum_filter_map_filter l0 (fun i => isAncestorB k u i) Q
    (fun q => decide (q.1 ≤ B)) c]
  change (((l0.filter fun i => isAncestorB k u i && decide (k i ≤ B)).map
    fun i => c (Q i)).sum) = _
  change (((((List.range (u - v)).reverse.map (fun i => i + v)).filter
    fun i => isAncestorB k u i && decide (k i ≤ B)).map fun i => c (Q i)).sum) = _
  rw [filter_map_comm (List.range (u - v)).reverse (fun i => i + v)
    (fun i => isAncestorB k u i && decide (k i ≤ B)) (fun i => c (Q i))]
  rw [sum_filter_map_ite (List.range (u - v)).reverse
    (fun r => isAncestorB k u (r + v) && decide (k (r + v) ≤ B))
    (fun r => c (Q (r + v)))]
  rw [sum_reverse_map_eq_finset (u - v)
    (fun r => if isAncestorB k u (r + v) && decide (k (r + v) ≤ B)
      then c (Q (r + v)) else 0)]
  have hadd_comm : (∑ i ∈ Finset.range (u - v),
      if isAncestorB k u (i + v) && decide (k (i + v) ≤ B)
        then c (Q (i + v)) else 0) =
      (∑ i ∈ Finset.range (u - v),
      if isAncestorB k u (v + i) && decide (k (v + i) ≤ B)
        then c (Q (v + i)) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Nat.add_comm i v]
  rw [hadd_comm, Finset.range_eq_Ico,
    Finset.sum_Ico_add (fun i =>
      if isAncestorB k u i && decide (k i ≤ B) then c (Q i) else 0) 0 (u - v) v]
  rw [zero_add, Nat.sub_add_cancel hv]
  unfold ancestorSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [k, Q]
  have hcond : (isAncestorB (arrangedWord x p) u i &&
      decide (arrangedWord x p i ≤ B)) = true ↔
      (arrangedWord x p i ≤ B ∧ isAncestor (arrangedWord x p) u i) := by
    rw [Bool.and_eq_true, decide_eq_true_eq, isAncestorB_eq_true, and_comm]
  by_cases h : arrangedWord x p i ≤ B ∧ isAncestor (arrangedWord x p) u i
  · have h' : (isAncestorB (arrangedWord x p) u i &&
        decide (arrangedWord x p i ≤ B)) = true := hcond.mpr h
    simp [h]
  · have h' : (isAncestorB (arrangedWord x p) u i &&
        decide (arrangedWord x p i ≤ B)) = false := by
      cases hb : (isAncestorB (arrangedWord x p) u i &&
          decide (arrangedWord x p i ≤ B)) <;>
        simp_all
    simp [h, h']

private lemma abs_distanceTerm_le {k : ℕ} {h : ℝ} (h0 : 0 ≤ h) (hk : h ≤ (k : ℝ)) :
    |distanceTerm k h| ≤ (k : ℝ) := by
  unfold distanceTerm
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hkh0 : 0 ≤ (k : ℝ) - h := by linarith
  have hmin0 : 0 ≤ min h ((k : ℝ) - h) := le_min h0 hkh0
  have hmin_le : min h ((k : ℝ) - h) ≤ (k : ℝ) := le_trans (min_le_left _ _) hk
  have hb0 : 0 ≤ h / 2 := by positivity
  have hb_le : h / 2 ≤ (k : ℝ) := by linarith
  rw [abs_le]
  constructor <;> linarith

private lemma residualGap_le_cast (k : ℕ → ℕ) (s t i : ℕ) :
    residualGap k s t i ≤ (k i : ℝ) := by
  have h1 := wordResidual_le k i s
  have h2 := wordResidual_le k i t
  have hle : ∀ r : ℕ, r ≤ k i - 1 → (r : ℝ) ≤ (k i : ℝ) := by
    intro r hr
    have hsub : ((k i - 1 : ℕ) : ℝ) ≤ (k i : ℝ) := by
      exact_mod_cast Nat.sub_le (k i) 1
    have hr' : (r : ℝ) ≤ ((k i - 1 : ℕ) : ℝ) := by exact_mod_cast hr
    linarith
  have ha : (wordResidual k i s : ℝ) ≤ (k i : ℝ) := hle _ h1
  have hb : (wordResidual k i t : ℝ) ≤ (k i : ℝ) := hle _ h2
  have ha0 : 0 ≤ (wordResidual k i s : ℝ) := Nat.cast_nonneg _
  have hb0 : 0 ≤ (wordResidual k i t : ℝ) := Nat.cast_nonneg _
  unfold residualGap
  rw [abs_le]
  constructor <;> linarith

private lemma sum_split_at_residual (k : ℕ → ℕ) {s t B : ℕ} (hst : s ≤ t) {a : ℕ} (has : a ≤ s)
    (hagree : ∀ i < a, wordResidual k i s = wordResidual k i t)
    (hzero : ∀ i, a < i → i < s → wordResidual k i t = 0)
    (F : ℕ → ℝ → ℝ) (hF0 : ∀ m, F m 0 = 0) :
    ∑ i ∈ Finset.range t,
        (if k i ≤ B then F (k i) (residualGap k s t i) else 0) =
      (if a < s then
          (if k a ≤ B then F (k a) (residualGap k s t a) else 0) else 0) +
      (∑ i ∈ Finset.Ico (if a < s then a + 1 else s) s,
        if k i ≤ B then F (k i) (wordResidual k i s : ℝ) else 0) +
      (∑ i ∈ Finset.Ico s t,
        if k i ≤ B then F (k i) (wordResidual k i t : ℝ) else 0) := by
  classical
  let g : ℕ → ℝ := fun i => if k i ≤ B then F (k i) (residualGap k s t i) else 0
  have hg0 : ∀ i < a, g i = 0 := by
    intro i hi
    have hres := hagree i hi
    simp [g, residualGap, hres, hF0]
  have hgap_t : ∀ i, s ≤ i → residualGap k s t i = (wordResidual k i t : ℝ) := by
    intro i hsi
    have hz : wordResidual k i s = 0 := by
      unfold wordResidual
      rw [ite_eq_right (not_lt.mpr hsi)]
    rw [residualGap, hz, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
  have hgap_s : ∀ i, a < i → i < s → residualGap k s t i = (wordResidual k i s : ℝ) := by
    intro i hai his
    have hz := hzero i hai his
    rw [residualGap, hz, Nat.cast_zero, sub_zero]
    exact abs_of_nonneg (Nat.cast_nonneg _)
  by_cases hlt : a < s
  · have hat : a < t := lt_of_lt_of_le hlt hst
    have hsum_range := Finset.sum_range_add_sum_Ico g (le_of_lt hat)
    rw [← hsum_range]
    have hsum_range_a : ∑ i ∈ Finset.range a, g i = 0 :=
      Finset.sum_eq_zero (fun i hi => hg0 i (Finset.mem_range.mp hi))
    rw [hsum_range_a, zero_add]
    have hIco_at : ∑ i ∈ Finset.Ico a t, g i = g a + ∑ i ∈ Finset.Ico (a + 1) t, g i := by
      have hset : Finset.Ico a t = insert a (Finset.Ico (a + 1) t) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
    rw [hIco_at]
    have hIco_split : ∑ i ∈ Finset.Ico (a + 1) t, g i =
        ∑ i ∈ Finset.Ico (a + 1) s, g i + ∑ i ∈ Finset.Ico s t, g i := by
      rw [← Finset.sum_Ico_consecutive g (by omega : a + 1 ≤ s) hst]
    rw [hIco_split]
    have hs_eq : ∑ i ∈ Finset.Ico (a + 1) s, g i =
        ∑ i ∈ Finset.Ico (a + 1) s,
          (if k i ≤ B then F (k i) (wordResidual k i s : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi_mem := Finset.mem_Ico.mp hi
      have hai : a < i := by omega
      have his : i < s := hi_mem.2
      dsimp [g]
      rw [hgap_s i hai his]
    have ht_eq : ∑ i ∈ Finset.Ico s t, g i =
        ∑ i ∈ Finset.Ico s t,
          (if k i ≤ B then F (k i) (wordResidual k i t : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hsi := (Finset.mem_Ico.mp hi).1
      dsimp [g]
      rw [hgap_t i hsi]
    rw [hs_eq, ht_eq]
    simp [g, hlt]
    ring
  · have heq : a = s := le_antisymm has (le_of_not_gt hlt)
    subst s
    have hsum_range := Finset.sum_range_add_sum_Ico g hst
    rw [← hsum_range]
    have hsum_range_a : ∑ i ∈ Finset.range a, g i = 0 :=
      Finset.sum_eq_zero (fun i hi => hg0 i (Finset.mem_range.mp hi))
    rw [hsum_range_a, zero_add]
    have ht_eq : ∑ i ∈ Finset.Ico a t, g i =
        ∑ i ∈ Finset.Ico a t,
          (if k i ≤ B then F (k i) (wordResidual k i t : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hai := (Finset.mem_Ico.mp hi).1
      dsimp [g]
      rw [hgap_t i hai]
    rw [ht_eq]
    simp

private def parityTerm (a : ℝ) (k : ℕ) (h : ℝ) : ℝ :=
  distanceTerm k h - (a / 2) * h

private lemma parityTerm_zero (a : ℝ) (k : ℕ) : parityTerm a k 0 = 0 := by
  simp [parityTerm, distanceTerm]

private lemma smallParityError_eq_sum_ite (a : ℝ) (B : ℕ) (k : ℕ → ℕ) (s t : ℕ) :
    smallParityError a B k s t =
      ∑ i ∈ Finset.range t,
        (if k i ≤ B then parityTerm a (k i) (residualGap k s t i) else 0) := rfl

private lemma abs_parityTerm_le {a : ℝ} (ha : 0 ≤ a) {k : ℕ} {h : ℝ}
    (h0 : 0 ≤ h) (hk : h ≤ (k : ℝ)) :
    |parityTerm a k h| ≤ (1 + a) * (k : ℝ) := by
  unfold parityTerm
  have h1 : |distanceTerm k h| ≤ (k : ℝ) := abs_distanceTerm_le h0 hk
  have h2 : |(a / 2) * h| = (a / 2) * h := by
    rw [abs_of_nonneg]
    exact mul_nonneg (by linarith) h0
  have h3 : |distanceTerm k h - (a / 2) * h| ≤
      |distanceTerm k h| + |(a / 2) * h| := abs_sub _ _
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
  have h4 : (a / 2) * h ≤ (a / 2) * (k : ℝ) :=
    mul_le_mul_of_nonneg_left hk (by linarith)
  have h5 : (a / 2) * (k : ℝ) ≤ a * (k : ℝ) := by
    apply mul_le_mul_of_nonneg_right _ hk0
    linarith
  linarith

private lemma sum_parityTerm_eq_ancestorSum {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (a : ℝ) (B : ℕ) {u v : ℕ} (_hv : v ≤ u) :
    ∑ i ∈ Finset.Ico v u,
        (if arrangedWord x p i ≤ B then
          parityTerm a (arrangedWord x p i) (wordResidual (arrangedWord x p) i u) else 0) =
      ancestorSum x p B (slotError a) u v := by
  classical
  let k := arrangedWord x p
  unfold ancestorSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hB : k i ≤ B
  · rw [ite_eq_left hB]
    by_cases ha : isAncestor k u i
    · rw [ite_eq_left ⟨hB, ha⟩]
      simp only [parityTerm, slotError]
    · have hz : wordResidual k i u = 0 :=
        wordResidual_eq_zero (k := k) (i := i) (b := u) (by simpa [isAncestor] using ha)
      rw [ite_eq_right (fun hp => ha hp.2), hz]
      simp [parityTerm, distanceTerm]
  · rw [ite_eq_right hB]
    rw [ite_eq_right (fun hp => hB hp.1)]

private lemma smallParityError_decomp {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    {s t B : ℕ} (hst : s ≤ t) (htn : t ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    ∃ (q b_s b_t : ℕ),
      q ≤ s ∧
      |(if q < s then
          (if arrangedWord x p q ≤ B then
            parityTerm a (arrangedWord x p q) (residualGap (arrangedWord x p) s t q) else 0)
        else 0)| ≤ (1 + a) * (B : ℝ) ∧
      smallParityError a B (arrangedWord x p) s t =
        (if q < s then
          (if arrangedWord x p q ≤ B then
            parityTerm a (arrangedWord x p q) (residualGap (arrangedWord x p) s t q) else 0)
        else 0) +
        windowSum B (slotError a)
          (arrangedRecords x (reversePerm n s (le_trans hst htn) p)) 0 b_s +
        windowSum B (slotError a)
          (arrangedRecords x (reversePerm n t htn p)) 0 b_t := by
  classical
  let k := arrangedWord x p
  let hs : s ≤ n := le_trans hst htn
  obtain ⟨q, hq, hagree, hzero⟩ := exists_wordResidual_split k hst
  let v_s : ℕ := if q < s then q + 1 else s
  have hv_s : v_s ≤ s := by
    dsimp [v_s]
    split_ifs <;> omega
  obtain ⟨b_s, hb_s⟩ := exists_take_eq_ancestors x p hs hv_s
  have hW_s : windowSum B (slotError a) (arrangedRecords x (reversePerm n s hs p)) 0 b_s =
      ancestorSum x p B (slotError a) s v_s :=
    windowSum_eq_ancestorSum x p (slotError a) hs hv_s hb_s
  obtain ⟨b_t, hb_t⟩ := exists_take_eq_ancestors x p htn hst
  have hW_t : windowSum B (slotError a) (arrangedRecords x (reversePerm n t htn p)) 0 b_t =
      ancestorSum x p B (slotError a) t s :=
    windowSum_eq_ancestorSum x p (slotError a) htn hst hb_t
  have hsplit := sum_split_at_residual (B := B) k hst hq hagree hzero
    (fun m h => parityTerm a m h) (fun m => parityTerm_zero a m)
  have hs_sum : (∑ i ∈ Finset.Ico (if q < s then q + 1 else s) s,
      if k i ≤ B then parityTerm a (k i) (wordResidual k i s : ℝ) else 0) =
      ancestorSum x p B (slotError a) s v_s := by
    have h := sum_parityTerm_eq_ancestorSum x p a B (u := s) (v := v_s) hv_s
    simpa [k, v_s] using h
  have ht_sum : (∑ i ∈ Finset.Ico s t,
      if k i ≤ B then parityTerm a (k i) (wordResidual k i t : ℝ) else 0) =
      ancestorSum x p B (slotError a) t s := by
    have h := sum_parityTerm_eq_ancestorSum x p a B (u := t) (v := s) hst
    simpa [k] using h
  have hE_bound : |(if q < s then
        (if k q ≤ B then parityTerm a (k q) (residualGap k s t q) else 0) else 0)| ≤
      (1 + a) * (B : ℝ) := by
    by_cases hlt : q < s
    · rw [ite_eq_left hlt]
      by_cases hkB : k q ≤ B
      · rw [ite_eq_left hkB]
        have h0 : 0 ≤ residualGap k s t q := abs_nonneg _
        have hle : residualGap k s t q ≤ (k q : ℝ) := residualGap_le_cast k s t q
        have hleB : (k q : ℝ) ≤ (B : ℝ) := by exact_mod_cast hkB
        have hterm : |parityTerm a (k q) (residualGap k s t q)| ≤
            (1 + a) * (k q : ℝ) := abs_parityTerm_le ha h0 hle
        have hmul : (1 + a) * (k q : ℝ) ≤ (1 + a) * (B : ℝ) :=
          mul_le_mul_of_nonneg_left hleB (by linarith)
        exact le_trans hterm hmul
      · rw [ite_eq_right hkB]
        have hnonneg : 0 ≤ (1 + a) * (B : ℝ) :=
          mul_nonneg (by linarith) (Nat.cast_nonneg B)
        simpa using hnonneg
    · rw [ite_eq_right hlt]
      have hnonneg : 0 ≤ (1 + a) * (B : ℝ) :=
        mul_nonneg (by linarith) (Nat.cast_nonneg B)
      simpa using hnonneg
  refine ⟨q, b_s, b_t, hq, hE_bound, ?_⟩
  rw [smallParityError_eq_sum_ite, hsplit, hs_sum, ht_sum, ← hW_s, ← hW_t]

private lemma smallParityError_bad_ordered {n : ℕ} (x : Fin n → ℕ) {a : ℝ} (ha : 0 ≤ a)
    {B : ℕ} {l : ℝ} (_hl : 0 < l) (hB : (1 + a) * (B : ℝ) ≤ l / 2)
    {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) {perm : Equiv.Perm (Fin n)}
    (h : l < |smallParityError a B (arrangedWord x perm) s t|) :
    (∃ i j : ℕ, l / 4 < |windowSum B (slotError a)
      (arrangedRecords x (reversePerm n s (le_trans hst htn) perm)) i j|) ∨
    (∃ i j : ℕ, l / 4 < |windowSum B (slotError a)
      (arrangedRecords x (reversePerm n t htn perm)) i j|) := by
  classical
  have hsn : s ≤ n := le_trans hst htn
  obtain ⟨q, b_s, b_t, hq, hbound, hdecomp⟩ :=
    smallParityError_decomp x perm hst htn (a := a) ha
  let E : ℝ := if q < s then (if arrangedWord x perm q ≤ B then
      parityTerm a (arrangedWord x perm q) (residualGap (arrangedWord x perm) s t q) else 0) else 0
  let Ws : ℝ := windowSum B (slotError a) (arrangedRecords x (reversePerm n s hsn perm)) 0 b_s
  let Wt : ℝ := windowSum B (slotError a) (arrangedRecords x (reversePerm n t htn perm)) 0 b_t
  have hdecomp' : smallParityError a B (arrangedWord x perm) s t = E + Ws + Wt := by
    simpa [E, Ws, Wt] using hdecomp
  by_cases hWs : ∃ i j : ℕ, l / 4 < |windowSum B (slotError a)
      (arrangedRecords x (reversePerm n s hsn perm)) i j|
  · exact Or.inl hWs
  · by_cases hWt : ∃ i j : ℕ, l / 4 < |windowSum B (slotError a)
        (arrangedRecords x (reversePerm n t htn perm)) i j|
    · exact Or.inr hWt
    · have hWs' : |Ws| ≤ l / 4 := by
        exact le_of_not_gt (fun hgt => hWs ⟨0, b_s, hgt⟩)
      have hWt' : |Wt| ≤ l / 4 := by
        exact le_of_not_gt (fun hgt => hWt ⟨0, b_t, hgt⟩)
      have hE' : |E| ≤ l / 2 := le_trans hbound hB
      have htri : |E + Ws + Wt| ≤ |E| + |Ws| + |Wt| := by
        calc |E + Ws + Wt| = |(E + Ws) + Wt| := rfl
          _ ≤ |E + Ws| + |Wt| := abs_add_le _ _
          _ ≤ |E| + |Ws| + |Wt| := by linarith [abs_add_le E Ws]
      have hle : |smallParityError a B (arrangedWord x perm) s t| ≤ l := by
        rw [hdecomp']
        linarith
      linarith

private lemma smallParityError_bad {n : ℕ} (x : Fin n → ℕ) {a : ℝ} (ha : 0 ≤ a)
    {B : ℕ} {l : ℝ} (hl : 0 < l) (hB : (1 + a) * (B : ℝ) ≤ l / 2)
    {perm : Equiv.Perm (Fin n)} {u v : Fin n}
    (h : l < |smallParityError a B (arrangedWord x perm) (min (u : ℕ) (v : ℕ))
      (max (u : ℕ) (v : ℕ))|) :
    (∃ i j : ℕ, l / 4 < |windowSum B (slotError a)
      (arrangedRecords x (reversePerm n (u : ℕ) (le_of_lt u.isLt) perm)) i j|) ∨
    (∃ i j : ℕ, l / 4 < |windowSum B (slotError a)
      (arrangedRecords x (reversePerm n (v : ℕ) (le_of_lt v.isLt) perm)) i j|) := by
  have hminle : min (u : ℕ) (v : ℕ) ≤ max (u : ℕ) (v : ℕ) := min_le_max
  have hmaxle : max (u : ℕ) (v : ℕ) ≤ n := le_of_lt (max_lt u.isLt v.isLt)
  have hord := smallParityError_bad_ordered x ha hl hB hminle hmaxle h
  rcases hord with h1 | h1
  · rcases le_total (u : ℕ) (v : ℕ) with huv | hvu
    · rw [reversePerm_congr (min_eq_left huv) _ (le_of_lt u.isLt)] at h1
      exact Or.inl h1
    · rw [reversePerm_congr (min_eq_right hvu) _ (le_of_lt v.isLt)] at h1
      exact Or.inr h1
  · rcases le_total (u : ℕ) (v : ℕ) with huv | hvu
    · rw [reversePerm_congr (max_eq_right huv) _ (le_of_lt v.isLt)] at h1
      exact Or.inr h1
    · rw [reversePerm_congr (max_eq_left hvu) _ (le_of_lt u.isLt)] at h1
      exact Or.inl h1

/-- The parity error at two uniform positions, after any cut, is controlled by the windows of records. -/
theorem measure_smallParityError_rotate_le
    {m : ℕ} (x : Fin m → ℕ) (hx : (∑ i, x i) + 1 = m)
    (cut : Equiv.Perm (Fin m) → ℕ) {a l : ℝ} (ha : 0 ≤ a) (hl : 0 < l) {B : ℕ}
    (hB : (1 + a) * (B : ℝ) ≤ l / 2) :
    uniformOn (univ : Set (Equiv.Perm (Fin m) × Fin m × Fin m))
      {p | l < |smallParityError a B (arrangedWord x (rotatePerm p.1 (cut p.1)))
        (min p.2.1 p.2.2 : Fin m) (max p.2.1 p.2.2 : Fin m)|} ≤
      2 * uniformOn (univ : Set (Equiv.Perm (Fin m)))
        {p | ∃ i j : ℕ, l / 4 < |windowSum B (slotError a) (arrangedRecords x p) i j|} := by
  classical
  have hsum0 : 0 ≤ ∑ i : Fin m, x i := Finset.sum_nonneg (fun i _ => Nat.zero_le _)
  have hm : 0 < m := by omega
  let Bad : Set (Equiv.Perm (Fin m)) :=
    {p | ∃ i j : ℕ, l / 4 < |windowSum B (slotError a) (arrangedRecords x p) i j|}
  have hrot : uniformOn (univ : Set (Equiv.Perm (Fin m) × Fin m × Fin m))
      {p | l < |smallParityError a B (arrangedWord x (rotatePerm p.1 (cut p.1)))
        (min p.2.1 p.2.2 : Fin m) (max p.2.1 p.2.2 : Fin m)|} ≤
      2 * uniformOn (univ : Set (Equiv.Perm (Fin m))) Bad := by
    apply uniformOn_rotate_le_of_bad cut hm Bad
    intro w hw
    have hw' : l < |smallParityError a B (arrangedWord x (rotatePerm w.1 (cut w.1)))
        (min (w.2.1 : ℕ) (w.2.2 : ℕ)) (max (w.2.1 : ℕ) (w.2.2 : ℕ))| := by
      simpa using hw
    exact smallParityError_bad x ha hl hB hw'
  simpa [Bad] using hrot

end LevyMaps
