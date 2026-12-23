module

public import LevyMaps.Proofs.Theorem12.RecordErrors
public import LevyMaps.Proofs.Theorem12.WordCodes

/-!
# Costs of the small degrees between two positions of a uniform arrangement

Between two fixed positions of a uniform arrangement of degrees with sum one less than their number, the
steps of small degree contribute to the variance about one third, and to the distance about one half, of
the variations of their residuals.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory

/-- The arrangement `p` of the degrees `x`, continued by zeros. -/
def arrangedWord {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (i : ℕ) : ℕ :=
  if h : i < n then x (p ⟨i, h⟩) else 0

/-- The variation between `s` and `t` of the residual of the step `i`. -/
def residualGap (k : ℕ → ℕ) (s t i : ℕ) : ℝ := |(wordResidual k i s : ℝ) - wordResidual k i t|

/-- The sum over the steps before `t` of degree at most `B` of the variance costs minus one third of the
variations of the residuals. -/
def smallVarianceError (B : ℕ) (k : ℕ → ℕ) (s t : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range t).filter fun i => k i ≤ B,
    (residualGap k s t i * (k i - residualGap k s t i) / (k i + 1) - residualGap k s t i / 3)

/-- The sum over the steps before `t` of degree at most `B` of the distance costs minus one half of the
variations of the residuals. -/
def smallDistanceError (B : ℕ) (k : ℕ → ℕ) (s t : ℕ) : ℝ :=
  ∑ i ∈ (Finset.range t).filter fun i => k i ≤ B,
    (min (residualGap k s t i) (k i - residualGap k s t i) - residualGap k s t i / 2)

/-- The variance cost minus one third of the variation of the residual. -/
def varianceTerm (k : ℕ) (h : ℝ) : ℝ :=
  h * ((k : ℝ) - h) / ((k : ℝ) + 1) - h / 3

/-- The distance cost minus one half of the variation of the residual. -/
def distanceTerm (k : ℕ) (h : ℝ) : ℝ :=
  min h ((k : ℝ) - h) - h / 2

private theorem exists_sum_recordRanks_eq_aux (d : ℕ) (x : List ℕ) :
    recordRanks d x = [] ∨
      ∃ j, 1 ≤ j ∧ j ≤ x.length ∧
        ((recordRanks d x).map fun q => (q.2 : ℤ)).sum =
          -(d : ℤ) + ((x.take j).map fun (k : ℕ) => (k : ℤ) - 1).sum := by
  induction x generalizing d with
  | nil =>
      exact Or.inl rfl
  | cons k x ih =>
      by_cases hdk : d < k
      · rw [recordRanks, ite_eq_left hdk]
        rcases ih 0 with hnil | ⟨j, hj1, hjlen, hsum⟩
        · right
          refine ⟨1, by omega, by simp, ?_⟩
          rw [hnil]
          have hsub : ((k - 1 - d : ℕ) : ℤ) = (k : ℤ) - 1 - (d : ℤ) := by omega
          simp [hsub]
          omega
        · right
          have hsum' : ((recordRanks 0 x).map fun q => (q.2 : ℤ)).sum =
              ((x.take j).map fun (k : ℕ) => (k : ℤ) - 1).sum := by
            simpa using hsum
          refine ⟨j + 1, by omega, by simp [hjlen], ?_⟩
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          rw [hsum']
          have hsub : ((k - 1 - d : ℕ) : ℤ) = (k : ℤ) - 1 - (d : ℤ) := by omega
          rw [hsub]
          omega
      · rw [recordRanks, ite_eq_right hdk]
        rcases ih (d + 1 - k) with hnil | ⟨j, hj1, hjlen, hsum⟩
        · exact Or.inl hnil
        · right
          have hsum' : ((recordRanks (d + 1 - k) x).map fun q => (q.2 : ℤ)).sum =
              -((d + 1 - k : ℕ) : ℤ) + ((x.take j).map fun (k : ℕ) => (k : ℤ) - 1).sum := hsum
          refine ⟨j + 1, by omega, by simp [hjlen], ?_⟩
          simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
          rw [hsum']
          have hsub : ((d + 1 - k : ℕ) : ℤ) = (d : ℤ) + 1 - (k : ℤ) := by omega
          rw [hsub]
          omega

private lemma recordRanks_mem_degree {d : ℕ} {l : List ℕ} {q : ℕ × ℕ}
    (hq : q ∈ recordRanks d l) : ∃ k ∈ l, q.1 = k := by
  induction l generalizing d with
  | nil => cases hq
  | cons a l ih =>
      by_cases h : d < a
      · rw [recordRanks, ite_eq_left h] at hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨a, by simp, rfl⟩
        · obtain ⟨k, hk, hqk⟩ := ih hq
          exact ⟨k, by simp [hk], hqk⟩
      · rw [recordRanks, ite_eq_right h] at hq
        obtain ⟨k, hk, hqk⟩ := ih hq
        exact ⟨k, by simp [hk], hqk⟩

private lemma arrangedRecords_mem_degree {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    {q : ℕ × ℕ} (hq : q ∈ arrangedRecords x p) : ∃ i : Fin n, q.1 = x i := by
  have hq' := hq
  unfold arrangedRecords at hq'
  obtain ⟨k, hk, hqk⟩ := recordRanks_mem_degree hq'
  rw [List.mem_ofFn] at hk
  obtain ⟨i, hi⟩ := hk
  exact ⟨p i, by rw [hqk, hi]⟩

theorem recordExcess_nonneg (l : List (ℕ × ℕ)) (hl : ∀ q ∈ l, q.2 < q.1) :
    0 ≤ recordExcess l := by
  unfold recordExcess
  induction l with
  | nil => simp
  | cons q l ih =>
      simp only [List.map_cons, List.sum_cons]
      have hq := hl q (by simp)
      have hrest : ∀ p ∈ l, p.2 < p.1 := fun p hp => hl p (by simp [hp])
      have h1 : (0 : ℝ) ≤ (q.1 : ℝ) - 1 := by
        exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ q.1 by omega))
      have h2 := ih hrest
      linarith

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

/-- The involution `i ↦ u - 1 - i` modulo `n`. -/
def rotVal (n u : ℕ) (hu : u ≤ n) (i : Fin n) : Fin n :=
  if h : (i : ℕ) < u then
    ⟨u - 1 - (i : ℕ), by omega⟩
  else
    ⟨n + u - 1 - (i : ℕ), by omega⟩

theorem rotVal_val (n u : ℕ) (hu : u ≤ n) (i : Fin n) :
    (rotVal n u hu i : ℕ) =
      if (i : ℕ) < u then u - 1 - (i : ℕ) else n + u - 1 - (i : ℕ) := by
  by_cases h : (i : ℕ) < u
  · unfold rotVal
    simp [h]
  · unfold rotVal
    simp [h]

theorem rotVal_involutive (n u : ℕ) (hu : u ≤ n) :
    Function.Involutive (rotVal n u hu) := by
  intro i
  apply Fin.ext
  by_cases h : (i : ℕ) < u
  · have h1 : (rotVal n u hu i : ℕ) = u - 1 - (i : ℕ) := by
      rw [rotVal_val]
      simp [h]
    have h2 : (u - 1 - (i : ℕ)) < u := by omega
    change (rotVal n u hu (rotVal n u hu i) : ℕ) = (i : ℕ)
    rw [rotVal_val, h1]
    simp [h2]
    omega
  · have h1 : (rotVal n u hu i : ℕ) = n + u - 1 - (i : ℕ) := by
      rw [rotVal_val]
      simp [h]
    have h2 : ¬ (n + u - 1 - (i : ℕ)) < u := by omega
    change (rotVal n u hu (rotVal n u hu i) : ℕ) = (i : ℕ)
    rw [rotVal_val, h1]
    simp [h2]
    omega

/-- The arrangement `p` read backwards, cyclically, from the position `u`. -/
def reversePerm (n u : ℕ) (hu : u ≤ n) (p : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) where
  toFun i := p (rotVal n u hu i)
  invFun i := rotVal n u hu (p.symm i)
  left_inv i := by
    dsimp only
    rw [Equiv.symm_apply_apply, rotVal_involutive n u hu i]
  right_inv i := by
    dsimp only
    rw [rotVal_involutive n u hu (p.symm i), Equiv.apply_symm_apply]

/-- Reading backwards from `u` is a bijection of the arrangements. -/
def reversePermEquiv (n u : ℕ) (hu : u ≤ n) :
    Equiv.Perm (Equiv.Perm (Fin n)) where
  toFun := reversePerm n u hu
  invFun := reversePerm n u hu
  left_inv p := by
    apply Equiv.ext
    intro i
    change p (rotVal n u hu (rotVal n u hu i)) = p i
    rw [rotVal_involutive n u hu]
  right_inv p := by
    apply Equiv.ext
    intro i
    change p (rotVal n u hu (rotVal n u hu i)) = p i
    rw [rotVal_involutive n u hu]

theorem arrangedWord_rotate {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    {u : ℕ} (hu : u ≤ n) {i : ℕ} (hi : i < n) :
    arrangedWord x (reversePerm n u hu p) i =
      arrangedWord x p (if i < u then u - 1 - i else n + u - 1 - i) := by
  simp only [arrangedWord, hi, ↓reduceDIte]
  by_cases hiu : i < u
  · have hj : u - 1 - i < n := by omega
    simp [hiu, hj, reversePerm, rotVal]
  · have hj : n + u - 1 - i < n := by omega
    simp [hiu, hj, reversePerm, rotVal]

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

private lemma list_sum_map_mono {α : Type*} (l : List α) {f g : α → ℝ}
    (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private lemma list_sum_map_nonneg {α : Type*} (l : List α) {f : α → ℝ}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_nonneg (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private lemma list_sum_take_le {α : Type*} (l : List α) (b : ℕ) {f : α → ℝ}
    (h : ∀ x ∈ l, 0 ≤ f x) :
    ((l.take b).map f).sum ≤ (l.map f).sum := by
  have hdecomp : l = l.take b ++ l.drop b := (List.take_append_drop b l).symm
  have hdrop : 0 ≤ ((l.drop b).map f).sum :=
    list_sum_map_nonneg (l.drop b) (fun x hx => h x (by
      rw [hdecomp]
      exact List.mem_append_right _ hx))
  calc
    ((l.take b).map f).sum ≤ ((l.take b).map f).sum + ((l.drop b).map f).sum := by
      linarith
    _ = ((l.take b ++ l.drop b).map f).sum := by rw [List.map_append, List.sum_append]
    _ = (l.map f).sum := by rw [← hdecomp]

private lemma list_sum_filter_le {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P]
    {f : α → ℝ} (h : ∀ x ∈ l, 0 ≤ f x) :
    ((l.filter P).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have hrest : ((l.filter P).map f).sum ≤ (l.map f).sum :=
        ih fun x hx => h x (by simp [hx])
      by_cases hP : P a
      · have hcons : List.filter P (a :: l) = a :: List.filter P l := by simp [hP]
        rw [hcons]
        simp only [List.map_cons, List.sum_cons]
        linarith
      · have hcons : List.filter P (a :: l) = List.filter P l := by simp [hP]
        rw [hcons]
        simp only [List.map_cons, List.sum_cons]
        have ha : 0 ≤ f a := h a (by simp)
        linarith

private lemma list_sum_map_mul_left {α : Type*} (l : List α) (a : ℝ) (f : α → ℝ) :
    ((l.map fun x => a * f x).sum) = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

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

private lemma smallVarianceError_eq_sum_ite (B : ℕ) (k : ℕ → ℕ) (s t : ℕ) :
    smallVarianceError B k s t =
      ∑ i ∈ Finset.range t,
        (if k i ≤ B then varianceTerm (k i) (residualGap k s t i) else 0) := by
  unfold smallVarianceError varianceTerm
  rw [Finset.sum_filter]

private lemma smallDistanceError_eq_sum_ite (B : ℕ) (k : ℕ → ℕ) (s t : ℕ) :
    smallDistanceError B k s t =
      ∑ i ∈ Finset.range t,
        (if k i ≤ B then distanceTerm (k i) (residualGap k s t i) else 0) := by
  unfold smallDistanceError distanceTerm
  rw [Finset.sum_filter]

private lemma varianceError_eq_varianceTerm (k r : ℕ) :
    varianceError (k, r) = varianceTerm k (r : ℝ) := rfl

private lemma abs_varianceTerm_le {k : ℕ} {h : ℝ} (h0 : 0 ≤ h) (hk : h ≤ (k : ℝ)) :
    |varianceTerm k h| ≤ (k : ℝ) := by
  unfold varianceTerm
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hkh0 : 0 ≤ (k : ℝ) - h := by linarith
  have hprod0 : 0 ≤ h * ((k : ℝ) - h) := mul_nonneg h0 hkh0
  have ha0 : 0 ≤ h * ((k : ℝ) - h) / ((k : ℝ) + 1) := div_nonneg hprod0 hkpos.le
  have hprod_le : h * ((k : ℝ) - h) ≤ (k : ℝ) * ((k : ℝ) + 1) := by
    have h1 : h * ((k : ℝ) - h) ≤ (k : ℝ) * ((k : ℝ) - h) :=
      mul_le_mul_of_nonneg_right hk hkh0
    have h2 : (k : ℝ) * ((k : ℝ) - h) ≤ (k : ℝ) * ((k : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0
    exact le_trans h1 h2
  have ha_le : h * ((k : ℝ) - h) / ((k : ℝ) + 1) ≤ (k : ℝ) := by
    rw [div_le_iff₀ hkpos]
    exact hprod_le
  have hb0 : 0 ≤ h / 3 := by positivity
  have hb_le : h / 3 ≤ (k : ℝ) := by
    have h1 : h / 3 ≤ (k : ℝ) / 3 := div_le_div_of_nonneg_right hk (by norm_num)
    have h2 : (k : ℝ) / 3 ≤ (k : ℝ) := by linarith
    exact le_trans h1 h2
  rw [abs_le]
  constructor <;> linarith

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

private lemma sum_variance_eq_ancestorSum {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (B : ℕ) {u v : ℕ} (_hv : v ≤ u) :
    ∑ i ∈ Finset.Ico v u,
        (if arrangedWord x p i ≤ B then
          varianceError (arrangedWord x p i, wordResidual (arrangedWord x p) i u) else 0) =
      ancestorSum x p B varianceError u v := by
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
    · have hz : wordResidual k i u = 0 :=
        wordResidual_eq_zero (k := k) (i := i) (b := u) (by simpa [isAncestor] using ha)
      rw [ite_eq_right (fun hp => ha hp.2), hz]
      simp [varianceError]
  · rw [ite_eq_right hB]
    rw [ite_eq_right (fun hp => hB hp.1)]

private lemma sum_distanceTerm_eq_ancestorSum {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (B : ℕ) {u v : ℕ} (_hv : v ≤ u) :
    ∑ i ∈ Finset.Ico v u,
        (if arrangedWord x p i ≤ B then
          distanceTerm (arrangedWord x p i) (wordResidual (arrangedWord x p) i u) else 0) =
      ancestorSum x p B distanceError u v +
        ancestorSum x p B (fun q => distanceBias q.1) u v := by
  classical
  let k := arrangedWord x p
  unfold ancestorSum
  rw [← Finset.sum_add_distrib, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hB : k i ≤ B
  · rw [ite_eq_left hB]
    by_cases ha : isAncestor k u i
    · rw [ite_eq_left ⟨hB, ha⟩]
      simp only [distanceTerm, distanceError]
      ring
    · have hz : wordResidual k i u = 0 :=
        wordResidual_eq_zero (k := k) (i := i) (b := u) (by simpa [isAncestor] using ha)
      rw [ite_eq_right (fun hp => ha hp.2), hz]
      simp [distanceTerm]
  · rw [ite_eq_right hB]
    rw [ite_eq_right (fun hp => hB hp.1)]

private lemma degree_one_le_of_mem_arrangedRecords {n : ℕ} (x : Fin n → ℕ)
    (p : Equiv.Perm (Fin n)) {q : ℕ × ℕ} (hq : q ∈ arrangedRecords x p) : 1 ≤ q.1 := by
  have h := lt_of_mem_recordRanks hq
  omega

/-- The error between two positions is one term plus a window of records read backwards from each position. -/
theorem smallVarianceError_decomp {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    {s t B : ℕ} (hst : s ≤ t) (htn : t ≤ n) :
    ∃ (a b_s b_t : ℕ),
      a ≤ s ∧
      |(if a < s then
          (if arrangedWord x p a ≤ B then
            varianceTerm (arrangedWord x p a) (residualGap (arrangedWord x p) s t a) else 0)
        else 0)| ≤ (B : ℝ) ∧
      smallVarianceError B (arrangedWord x p) s t =
        (if a < s then
          (if arrangedWord x p a ≤ B then
            varianceTerm (arrangedWord x p a) (residualGap (arrangedWord x p) s t a) else 0)
        else 0) +
        windowSum B varianceError
          (arrangedRecords x (reversePerm n s (le_trans hst htn) p)) 0 b_s +
        windowSum B varianceError
          (arrangedRecords x (reversePerm n t htn p)) 0 b_t := by
  classical
  let k := arrangedWord x p
  let hs : s ≤ n := le_trans hst htn
  obtain ⟨a, ha, hagree, hzero⟩ := exists_wordResidual_split k hst
  let v_s : ℕ := if a < s then a + 1 else s
  have hv_s : v_s ≤ s := by
    dsimp [v_s]
    split_ifs <;> omega
  obtain ⟨b_s, hb_s⟩ := exists_take_eq_ancestors x p hs hv_s
  have hW_s : windowSum B varianceError (arrangedRecords x (reversePerm n s hs p)) 0 b_s =
      ancestorSum x p B varianceError s v_s :=
    windowSum_eq_ancestorSum x p varianceError hs hv_s hb_s
  obtain ⟨b_t, hb_t⟩ := exists_take_eq_ancestors x p htn hst
  have hW_t : windowSum B varianceError (arrangedRecords x (reversePerm n t htn p)) 0 b_t =
      ancestorSum x p B varianceError t s :=
    windowSum_eq_ancestorSum x p varianceError htn hst hb_t
  have hsplit := sum_split_at_residual (B := B) k hst ha hagree hzero
    (fun m h => varianceTerm m h) (fun m => by simp [varianceTerm])
  have hs_sum : (∑ i ∈ Finset.Ico (if a < s then a + 1 else s) s,
      if k i ≤ B then varianceTerm (k i) (wordResidual k i s : ℝ) else 0) =
      ancestorSum x p B varianceError s v_s := by
    have h := sum_variance_eq_ancestorSum x p B (u := s) (v := v_s) hv_s
    simpa [k, v_s, varianceError_eq_varianceTerm] using h
  have ht_sum : (∑ i ∈ Finset.Ico s t,
      if k i ≤ B then varianceTerm (k i) (wordResidual k i t : ℝ) else 0) =
      ancestorSum x p B varianceError t s := by
    have h := sum_variance_eq_ancestorSum x p B (u := t) (v := s) hst
    simpa [k, varianceError_eq_varianceTerm] using h
  have hE_bound : |(if a < s then
        (if k a ≤ B then varianceTerm (k a) (residualGap k s t a) else 0) else 0)| ≤ (B : ℝ) := by
    by_cases hlt : a < s
    · rw [ite_eq_left hlt]
      by_cases hkB : k a ≤ B
      · rw [ite_eq_left hkB]
        have h0 : 0 ≤ residualGap k s t a := abs_nonneg _
        have hle : residualGap k s t a ≤ (k a : ℝ) := residualGap_le_cast k s t a
        have hleB : (k a : ℝ) ≤ (B : ℝ) := by exact_mod_cast hkB
        exact le_trans (abs_varianceTerm_le h0 hle) hleB
      · rw [ite_eq_right hkB]
        simp
    · rw [ite_eq_right hlt]
      simp
  refine ⟨a, b_s, b_t, ha, hE_bound, ?_⟩
  rw [smallVarianceError_eq_sum_ite, hsplit, hs_sum, ht_sum, ← hW_s, ← hW_t]

/-- The error between two positions is one term plus a window of records read backwards from each position. -/
theorem smallDistanceError_decomp {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    {s t B : ℕ} (hst : s ≤ t) (htn : t ≤ n) :
    ∃ (a b_s b_t : ℕ),
      a ≤ s ∧
      |(if a < s then
          (if arrangedWord x p a ≤ B then
            distanceTerm (arrangedWord x p a) (residualGap (arrangedWord x p) s t a) else 0)
        else 0)| ≤ (B : ℝ) ∧
      smallDistanceError B (arrangedWord x p) s t =
        (if a < s then
          (if arrangedWord x p a ≤ B then
            distanceTerm (arrangedWord x p a) (residualGap (arrangedWord x p) s t a) else 0)
        else 0) +
        windowSum B distanceError
          (arrangedRecords x (reversePerm n s (le_trans hst htn) p)) 0 b_s +
        windowSum B distanceError
          (arrangedRecords x (reversePerm n t htn p)) 0 b_t +
        windowSum B (fun q => distanceBias q.1)
          (arrangedRecords x (reversePerm n s (le_trans hst htn) p)) 0 b_s +
        windowSum B (fun q => distanceBias q.1)
          (arrangedRecords x (reversePerm n t htn p)) 0 b_t := by
  classical
  let k := arrangedWord x p
  let hs : s ≤ n := le_trans hst htn
  obtain ⟨a, ha, hagree, hzero⟩ := exists_wordResidual_split k hst
  let v_s : ℕ := if a < s then a + 1 else s
  have hv_s : v_s ≤ s := by
    dsimp [v_s]
    split_ifs <;> omega
  obtain ⟨b_s, hb_s⟩ := exists_take_eq_ancestors x p hs hv_s
  have hW_s_err : windowSum B distanceError (arrangedRecords x (reversePerm n s hs p)) 0 b_s =
      ancestorSum x p B distanceError s v_s :=
    windowSum_eq_ancestorSum x p distanceError hs hv_s hb_s
  have hW_s_bias : windowSum B (fun q => distanceBias q.1)
      (arrangedRecords x (reversePerm n s hs p)) 0 b_s =
      ancestorSum x p B (fun q => distanceBias q.1) s v_s :=
    windowSum_eq_ancestorSum x p (fun q => distanceBias q.1) hs hv_s hb_s
  obtain ⟨b_t, hb_t⟩ := exists_take_eq_ancestors x p htn hst
  have hW_t_err : windowSum B distanceError (arrangedRecords x (reversePerm n t htn p)) 0 b_t =
      ancestorSum x p B distanceError t s :=
    windowSum_eq_ancestorSum x p distanceError htn hst hb_t
  have hW_t_bias : windowSum B (fun q => distanceBias q.1)
      (arrangedRecords x (reversePerm n t htn p)) 0 b_t =
      ancestorSum x p B (fun q => distanceBias q.1) t s :=
    windowSum_eq_ancestorSum x p (fun q => distanceBias q.1) htn hst hb_t
  have hsplit := sum_split_at_residual (B := B) k hst ha hagree hzero
    (fun m h => distanceTerm m h) (fun m => by simp [distanceTerm])
  have hs_sum : (∑ i ∈ Finset.Ico (if a < s then a + 1 else s) s,
      if k i ≤ B then distanceTerm (k i) (wordResidual k i s : ℝ) else 0) =
      ancestorSum x p B distanceError s v_s +
        ancestorSum x p B (fun q => distanceBias q.1) s v_s := by
    have h := sum_distanceTerm_eq_ancestorSum x p B (u := s) (v := v_s) hv_s
    simpa [k, v_s] using h
  have ht_sum : (∑ i ∈ Finset.Ico s t,
      if k i ≤ B then distanceTerm (k i) (wordResidual k i t : ℝ) else 0) =
      ancestorSum x p B distanceError t s +
        ancestorSum x p B (fun q => distanceBias q.1) t s := by
    have h := sum_distanceTerm_eq_ancestorSum x p B (u := t) (v := s) hst
    simpa [k] using h
  have hE_bound : |(if a < s then
        (if k a ≤ B then distanceTerm (k a) (residualGap k s t a) else 0) else 0)| ≤ (B : ℝ) := by
    by_cases hlt : a < s
    · rw [ite_eq_left hlt]
      by_cases hkB : k a ≤ B
      · rw [ite_eq_left hkB]
        have h0 : 0 ≤ residualGap k s t a := abs_nonneg _
        have hle : residualGap k s t a ≤ (k a : ℝ) := residualGap_le_cast k s t a
        have hleB : (k a : ℝ) ≤ (B : ℝ) := by exact_mod_cast hkB
        exact le_trans (abs_distanceTerm_le h0 hle) hleB
      · rw [ite_eq_right hkB]
        simp
    · rw [ite_eq_right hlt]
      simp
  refine ⟨a, b_s, b_t, ha, hE_bound, ?_⟩
  rw [smallDistanceError_eq_sum_ite, hsplit, hs_sum, ht_sum,
    ← hW_s_err, ← hW_s_bias, ← hW_t_err, ← hW_t_bias]
  ring

theorem windowSum_distanceBias_nonneg {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (B b : ℕ) :
    0 ≤ windowSum B (fun q => distanceBias q.1) (arrangedRecords x p) 0 b := by
  classical
  unfold windowSum
  rw [List.drop_zero]
  apply list_sum_map_nonneg
  intro q hq
  have hq_take : q ∈ (arrangedRecords x p).take b := (List.mem_filter.mp hq).1
  have hqL : q ∈ arrangedRecords x p := mem_take_of_mem hq_take
  exact distanceBias_nonneg (degree_one_le_of_mem_arrangedRecords x p hqL)

theorem windowSum_distanceBias_le {n : ℕ} (x : Fin n → ℕ) (D : ℕ) (hD : 2 ≤ D)
    (hxD : ∀ i, x i ≤ 1 ∨ D ≤ x i) (p : Equiv.Perm (Fin n)) (B b : ℕ) {K : ℝ}
    (he : recordExcess (arrangedRecords x p) ≤ K) :
    windowSum B (fun q => distanceBias q.1) (arrangedRecords x p) 0 b ≤
      K / (4 * ((D : ℝ) - 1)) := by
  classical
  let L := arrangedRecords x p
  let selected := (L.take b).filter fun q => q.1 ≤ B
  let den : ℝ := 4 * ((D : ℝ) - 1)
  have hdenpos : 0 < den := by
    have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    dsimp [den]
    linarith
  have hpoint : ∀ q ∈ selected,
      distanceBias q.1 ≤ ((q.1 : ℝ) - 1) / den := by
    intro q hq
    have hqtake : q ∈ L.take b := (List.mem_filter.mp hq).1
    have hqL : q ∈ L := mem_take_of_mem hqtake
    have hk1 : 1 ≤ q.1 := degree_one_le_of_mem_arrangedRecords x p hqL
    obtain ⟨i, hi⟩ := arrangedRecords_mem_degree x p hqL
    have hxi : x i ≤ 1 ∨ D ≤ x i := hxD i
    rw [hi] at hk1 ⊢
    rcases hxi with hle1 | hgeD
    · have hk1' : x i = 1 := by omega
      rw [hk1', distanceBias_one]
      simp
    · have hbias := distanceBias_le (k := x i) (by exact_mod_cast hk1)
      have hfour : (1 : ℝ) / 4 ≤ ((x i : ℝ) - 1) / den := by
        have hge : (D : ℝ) ≤ (x i : ℝ) := by exact_mod_cast hgeD
        dsimp [den]
        rw [div_le_div_iff₀ (by norm_num) hdenpos]
        linarith
      exact le_trans hbias hfour
  have hsum_le : windowSum B (fun q => distanceBias q.1) L 0 b ≤
      (selected.map fun q => ((q.1 : ℝ) - 1) / den).sum := by
    unfold windowSum
    rw [List.drop_zero]
    change (selected.map fun q => distanceBias q.1).sum ≤ _
    exact list_sum_map_mono selected hpoint
  have hfactor : (selected.map fun q => ((q.1 : ℝ) - 1) / den).sum =
      (1 / den) * (selected.map fun q => (q.1 : ℝ) - 1).sum := by
    calc
      (selected.map fun q => ((q.1 : ℝ) - 1) / den).sum
          = (selected.map fun q => (1 / den) * ((q.1 : ℝ) - 1)).sum := by
              congr 1
              apply List.map_congr_left
              intro q _
              ring
      _ = (1 / den) * (selected.map fun q => (q.1 : ℝ) - 1).sum :=
              list_sum_map_mul_left selected (1 / den) (fun q => (q.1 : ℝ) - 1)
  have hnonnegL : ∀ q ∈ L, 0 ≤ (q.1 : ℝ) - 1 := by
    intro q hq
    exact sub_nonneg.mpr (by
      have hk : 1 ≤ q.1 := degree_one_le_of_mem_arrangedRecords x p hq
      exact_mod_cast hk)
  have hfilter_le : (selected.map fun q => (q.1 : ℝ) - 1).sum ≤
      ((L.take b).map fun q => (q.1 : ℝ) - 1).sum := by
    dsimp [selected]
    exact list_sum_filter_le (L.take b) (fun q => q.1 ≤ B) (fun q hq =>
      hnonnegL q (mem_take_of_mem hq))
  have htake_le : ((L.take b).map fun q => (q.1 : ℝ) - 1).sum ≤
      (L.map fun q => (q.1 : ℝ) - 1).sum :=
    list_sum_take_le L b hnonnegL
  have hrecord_le : (L.map fun q => (q.1 : ℝ) - 1).sum ≤ K := by
    have : (L.map fun q => (q.1 : ℝ) - 1).sum = recordExcess L := rfl
    rw [this]
    exact he
  have hsel_le : (selected.map fun q => (q.1 : ℝ) - 1).sum ≤ K :=
    le_trans (le_trans hfilter_le htake_le) hrecord_le
  have hinv : 0 ≤ 1 / den := by positivity
  calc
    windowSum B (fun q => distanceBias q.1) L 0 b
        ≤ (selected.map fun q => ((q.1 : ℝ) - 1) / den).sum := hsum_le
    _ = (1 / den) * (selected.map fun q => (q.1 : ℝ) - 1).sum := hfactor
    _ ≤ (1 / den) * K := mul_le_mul_of_nonneg_left hsel_le hinv
    _ = K / den := by ring

private lemma list_map_cast_sub_one (l : List ℕ) :
    List.map (fun k : ℤ => k - 1) (List.flatMap (fun a : ℕ => [(a : ℤ)]) l) =
      l.map (fun k : ℕ => (k : ℤ) - 1) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The sum of the overshoots at the records is a value of the walk. -/
theorem exists_sum_recordRanks_eq (x : List ℕ) :
    ∃ j ≤ x.length, (((recordRanks 0 x).map fun q => (q.2 : ℤ)).sum) =
      ((x.take j).map fun k => (k : ℤ) - 1).sum := by
  rcases exists_sum_recordRanks_eq_aux 0 x with hnil | ⟨j, -, hjlen, hsum⟩
  · refine ⟨0, Nat.zero_le _, ?_⟩
    rw [hnil]
    simp
  · refine ⟨j, hjlen, ?_⟩
    simp only [List.bind_eq_flatMap, List.pure_def]
    rw [list_map_cast_sub_one (x.take j)]
    simpa using hsum

/-- The uniform law on a finite set is invariant under bijections. -/
theorem uniformOn_preimage_bijection {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    [MeasurableSingletonClass Ω] (e : Ω ≃ Ω) (S : Set Ω) :
    uniformOn (univ : Set Ω) (e ⁻¹' S) = uniformOn (univ : Set Ω) S := by
  classical
  have hpre : (Finset.univ.filter (fun x : Ω => e x ∈ S) : Set Ω) = e ⁻¹' S := by
    ext x
    simp
  have hset : (Finset.univ.filter (fun x : Ω => x ∈ S) : Set Ω) = S := by
    ext x
    simp
  have hcard : (Finset.univ.filter (fun x : Ω => e x ∈ S)).card =
      (Finset.univ.filter (fun x : Ω => x ∈ S)).card := by
    refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro y hy
      refine ⟨e.symm y, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simpa using hy
  rw [← hpre, ← hset]
  simp only [← Finset.coe_univ]
  rw [uniformOn_apply_finset, uniformOn_apply_finset]
  simp [hcard]

variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]

/-- Between two fixed positions, the variance costs of the small degrees are close to one third of the
variations of the residuals. -/
theorem measure_smallVarianceError_le (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n) {s t : ℕ} (hst : s ≤ t)
    (htn : t ≤ n) {B : ℕ} (K : ℝ) {l : ℝ} (hl : 0 < l) (hB : (B : ℝ) ≤ l / 3) :
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | l ≤ |smallVarianceError B (arrangedWord x p) s t|} ≤
      ENNReal.ofReal (144 * B * K / l ^ 2) + 2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
        {p | K < recordExcess (arrangedRecords x p)} := by
  classical
  let Ω := Equiv.Perm (Fin n)
  let hs : s ≤ n := le_trans hst htn
  let E : Set Ω := {p | K < recordExcess (arrangedRecords x p)}
  by_cases hKneg : K < 0
  · have hEuniv : E = Set.univ := by
      ext p
      simp only [E, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hnonneg : 0 ≤ recordExcess (arrangedRecords x p) :=
        recordExcess_nonneg _ (fun q hq => lt_of_mem_recordRanks hq)
      linarith
    have hSle : uniformOn (univ : Set Ω)
        {p | l ≤ |smallVarianceError B (arrangedWord x p) s t|} ≤ 1 := by
      calc
        _ ≤ uniformOn (univ : Set Ω) (Set.univ : Set Ω) := measure_mono (subset_univ _)
        _ = 1 := uniformOn_self Set.finite_univ Set.univ_nonempty
    have hrhs : (1 : ENNReal) ≤ ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) +
        2 * uniformOn (univ : Set Ω) E := by
      rw [hEuniv, uniformOn_self Set.finite_univ Set.univ_nonempty]
      have hzero : 0 ≤ ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) := zero_le
      calc
        (1 : ENNReal) ≤ 2 := by norm_num
        _ = 0 + 2 * 1 := by simp
        _ ≤ ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) + 2 * 1 :=
            add_le_add hzero le_rfl
    exact le_trans hSle hrhs
  · have hK : 0 ≤ K := le_of_not_gt hKneg
    let μ := uniformOn (univ : Set Ω)
    let E_s : Set Ω :=
      {p | K < recordExcess (arrangedRecords x (reversePerm n s hs p))}
    let E_t : Set Ω :=
      {p | K < recordExcess (arrangedRecords x (reversePerm n t htn p))}
    let D_s : Set Ω :=
      {p | recordExcess (arrangedRecords x (reversePerm n s hs p)) ≤ K ∧
        ∃ b : ℕ, l / 3 ≤ |windowSum B varianceError
          (arrangedRecords x (reversePerm n s hs p)) 0 b|}
    let D_t : Set Ω :=
      {p | recordExcess (arrangedRecords x (reversePerm n t htn p)) ≤ K ∧
        ∃ b : ℕ, l / 3 ≤ |windowSum B varianceError
          (arrangedRecords x (reversePerm n t htn p)) 0 b|}
    have hsub : {p : Ω | l ≤ |smallVarianceError B (arrangedWord x p) s t|} ⊆
        (E_s ∪ E_t) ∪ (D_s ∪ D_t) := by
      intro p hp
      obtain ⟨a, b_s, b_t, ha, hEa, hdec⟩ :=
        smallVarianceError_decomp x p hst htn (B := B)
      let Ea : ℝ := if a < s then
        (if arrangedWord x p a ≤ B then
          varianceTerm (arrangedWord x p a)
            (residualGap (arrangedWord x p) s t a) else 0) else 0
      let Ws : ℝ := windowSum B varianceError
        (arrangedRecords x (reversePerm n s hs p)) 0 b_s
      let Wt : ℝ := windowSum B varianceError
        (arrangedRecords x (reversePerm n t htn p)) 0 b_t
      have hpabs : l ≤ |Ea + Ws + Wt| := by
        simpa [Ea, Ws, Wt, hdec] using hp
      have hEa_le : |Ea| ≤ l / 3 := le_trans hEa hB
      have htri : |Ea + Ws + Wt| ≤ |Ea| + |Ws| + |Wt| := by
        calc
          |Ea + Ws + Wt| = |(Ea + Ws) + Wt| := rfl
          _ ≤ |Ea + Ws| + |Wt| := abs_add_le _ _
          _ ≤ (|Ea| + |Ws|) + |Wt| := by
                linarith [abs_add_le Ea Ws]
      have hsum_abs : 2 * l / 3 ≤ |Ws| + |Wt| := by linarith
      by_cases hWs : l / 3 ≤ |Ws|
      · by_cases hEs : p ∈ E_s
        · exact Or.inl (Or.inl hEs)
        · exact Or.inr (Or.inl ⟨le_of_not_gt (by simpa [E_s] using hEs),
            ⟨b_s, by simpa [Ws] using hWs⟩⟩)
      · have hWlt : |Ws| < l / 3 := lt_of_not_ge hWs
        have hWt : l / 3 ≤ |Wt| := by linarith
        by_cases hEt : p ∈ E_t
        · exact Or.inl (Or.inr hEt)
        · exact Or.inr (Or.inr ⟨le_of_not_gt (by simpa [E_t] using hEt),
            ⟨b_t, by simpa [Wt] using hWt⟩⟩)
    let T : Set Ω :=
      {q | recordExcess (arrangedRecords x q) ≤ K ∧
        ∃ a b : ℕ, l / 3 ≤ |windowSum B varianceError (arrangedRecords x q) a b|}
    let a72 : ENNReal := ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2)
    have h72nonneg : 0 ≤ 72 * (B : ℝ) * K / l ^ 2 := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg B)) hK
      · exact sq_nonneg l
    have hE_s : μ E_s = μ E := by
      change uniformOn (univ : Set Ω) ((reversePermEquiv n s hs) ⁻¹' E) =
        uniformOn (univ : Set Ω) E
      exact uniformOn_preimage_bijection (reversePermEquiv n s hs) E
    have hE_t : μ E_t = μ E := by
      change uniformOn (univ : Set Ω) ((reversePermEquiv n t htn) ⁻¹' E) =
        uniformOn (univ : Set Ω) E
      exact uniformOn_preimage_bijection (reversePermEquiv n t htn) E
    have hDs_sub : D_s ⊆ (reversePermEquiv n s hs) ⁻¹' T := by
      intro p hp
      rcases hp with ⟨hle, b, hb⟩
      change recordExcess (arrangedRecords x (reversePerm n s hs p)) ≤ K ∧
        ∃ a b : ℕ, l / 3 ≤ |windowSum B varianceError
          (arrangedRecords x (reversePerm n s hs p)) a b|
      exact ⟨hle, 0, b, by simpa using hb⟩
    have hDt_sub : D_t ⊆ (reversePermEquiv n t htn) ⁻¹' T := by
      intro p hp
      rcases hp with ⟨hle, b, hb⟩
      change recordExcess (arrangedRecords x (reversePerm n t htn p)) ≤ K ∧
        ∃ a b : ℕ, l / 3 ≤ |windowSum B varianceError
          (arrangedRecords x (reversePerm n t htn p)) a b|
      exact ⟨hle, 0, b, by simpa using hb⟩
    have hDs : μ D_s ≤ a72 := by
      calc
        μ D_s ≤ μ ((reversePermEquiv n s hs) ⁻¹' T) := measure_mono hDs_sub
        _ = μ T := uniformOn_preimage_bijection (reversePermEquiv n s hs) T
        _ ≤ ENNReal.ofReal (8 * (B : ℝ) * K / (l / 3) ^ 2) := by
              simpa [μ] using
                measure_varianceError_le x hx B K (l := l / 3) (by linarith : 0 < l / 3)
        _ = a72 := by
              dsimp [a72]
              congr 1
              field_simp [ne_of_gt hl]
              ring
    have hDt : μ D_t ≤ a72 := by
      calc
        μ D_t ≤ μ ((reversePermEquiv n t htn) ⁻¹' T) := measure_mono hDt_sub
        _ = μ T := uniformOn_preimage_bijection (reversePermEquiv n t htn) T
        _ ≤ ENNReal.ofReal (8 * (B : ℝ) * K / (l / 3) ^ 2) := by
              simpa [μ] using
                measure_varianceError_le x hx B K (l := l / 3) (by linarith : 0 < l / 3)
        _ = a72 := by
              dsimp [a72]
              congr 1
              field_simp [ne_of_gt hl]
              ring
    have hsum72 : a72 + a72 = ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) := by
      dsimp [a72]
      rw [← ENNReal.ofReal_add h72nonneg h72nonneg]
      congr 1
      field_simp [ne_of_gt hl]
      ring
    have hfinal : μ {p : Ω | l ≤ |smallVarianceError B (arrangedWord x p) s t|} ≤
        ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) + 2 * μ E := by
      calc
        μ {p : Ω | l ≤ |smallVarianceError B (arrangedWord x p) s t|}
            ≤ μ ((E_s ∪ E_t) ∪ (D_s ∪ D_t)) := measure_mono hsub
        _ ≤ μ (E_s ∪ E_t) + μ (D_s ∪ D_t) := measure_union_le _ _
        _ ≤ (μ E_s + μ E_t) + (μ D_s + μ D_t) :=
              add_le_add (measure_union_le _ _) (measure_union_le _ _)
        _ ≤ (μ E + μ E) + (a72 + a72) := by
              exact add_le_add (add_le_add hE_s.le hE_t.le) (add_le_add hDs hDt)
        _ = (a72 + a72) + (μ E + μ E) := by ac_rfl
        _ = (a72 + a72) + 2 * μ E := by rw [two_mul]
        _ = ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) + 2 * μ E := by rw [hsum72]
    simpa [Ω, μ, E] using hfinal

/-- Between two fixed positions, if all the degrees larger than `1` are at least `D`, the distance costs of
the small degrees are close to one half of the variations of the residuals. -/
theorem measure_smallDistanceError_le (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n) {s t : ℕ} (hst : s ≤ t)
    (htn : t ≤ n) {B D : ℕ} (hD : 2 ≤ D) (hxD : ∀ i, x i ≤ 1 ∨ D ≤ x i) (K : ℝ) {l : ℝ} (hl : 0 < l)
    (hB : (B : ℝ) ≤ l / 3) :
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | l + K / (2 * (D - 1)) ≤ |smallDistanceError B (arrangedWord x p) s t|} ≤
      ENNReal.ofReal (144 * B * K / l ^ 2) + 2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
        {p | K < recordExcess (arrangedRecords x p)} := by
  classical
  let Ω := Equiv.Perm (Fin n)
  let hs : s ≤ n := le_trans hst htn
  let E : Set Ω := {p | K < recordExcess (arrangedRecords x p)}
  by_cases hKneg : K < 0
  · have hEuniv : E = Set.univ := by
      ext p
      simp only [E, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hnonneg : 0 ≤ recordExcess (arrangedRecords x p) :=
        recordExcess_nonneg _ (fun q hq => lt_of_mem_recordRanks hq)
      linarith
    have hSle : uniformOn (univ : Set Ω)
        {p | l + K / (2 * (D - 1)) ≤ |smallDistanceError B (arrangedWord x p) s t|} ≤ 1 := by
      calc
        _ ≤ uniformOn (univ : Set Ω) (Set.univ : Set Ω) := measure_mono (subset_univ _)
        _ = 1 := uniformOn_self Set.finite_univ Set.univ_nonempty
    have hrhs : (1 : ENNReal) ≤ ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) +
        2 * uniformOn (univ : Set Ω) E := by
      rw [hEuniv, uniformOn_self Set.finite_univ Set.univ_nonempty]
      have hzero : 0 ≤ ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) := zero_le
      calc
        (1 : ENNReal) ≤ 2 := by norm_num
        _ = 0 + 2 * 1 := by simp
        _ ≤ ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) + 2 * 1 :=
            add_le_add hzero le_rfl
    exact le_trans hSle hrhs
  · have hK : 0 ≤ K := le_of_not_gt hKneg
    let μ := uniformOn (univ : Set Ω)
    let E_s : Set Ω :=
      {p | K < recordExcess (arrangedRecords x (reversePerm n s hs p))}
    let E_t : Set Ω :=
      {p | K < recordExcess (arrangedRecords x (reversePerm n t htn p))}
    let D_s : Set Ω :=
      {p | recordExcess (arrangedRecords x (reversePerm n s hs p)) ≤ K ∧
        ∃ b : ℕ, l / 3 ≤ |windowSum B distanceError
          (arrangedRecords x (reversePerm n s hs p)) 0 b|}
    let D_t : Set Ω :=
      {p | recordExcess (arrangedRecords x (reversePerm n t htn p)) ≤ K ∧
        ∃ b : ℕ, l / 3 ≤ |windowSum B distanceError
          (arrangedRecords x (reversePerm n t htn p)) 0 b|}
    have hsub : {p : Ω |
        l + K / (2 * (D - 1)) ≤ |smallDistanceError B (arrangedWord x p) s t|} ⊆
        (E_s ∪ E_t) ∪ (D_s ∪ D_t) := by
      intro p hp
      obtain ⟨a, b_s, b_t, ha, hEa, hdec⟩ :=
        smallDistanceError_decomp x p hst htn (B := B)
      let Ea : ℝ := if a < s then
        (if arrangedWord x p a ≤ B then
          distanceTerm (arrangedWord x p a)
            (residualGap (arrangedWord x p) s t a) else 0) else 0
      let Ws : ℝ := windowSum B distanceError
        (arrangedRecords x (reversePerm n s hs p)) 0 b_s
      let Wt : ℝ := windowSum B distanceError
        (arrangedRecords x (reversePerm n t htn p)) 0 b_t
      let Bs : ℝ := windowSum B (fun q => distanceBias q.1)
        (arrangedRecords x (reversePerm n s hs p)) 0 b_s
      let Bt : ℝ := windowSum B (fun q => distanceBias q.1)
        (arrangedRecords x (reversePerm n t htn p)) 0 b_t
      have hpabs : l + K / (2 * ((D : ℝ) - 1)) ≤ |Ea + Ws + Wt + Bs + Bt| := by
        simpa [Ea, Ws, Wt, Bs, Bt, hdec] using hp
      by_cases hEs : p ∈ E_s
      · exact Or.inl (Or.inl hEs)
      · by_cases hEt : p ∈ E_t
        · exact Or.inl (Or.inr hEt)
        · by_cases hDs : p ∈ D_s
          · exact Or.inr (Or.inl hDs)
          · by_cases hDt : p ∈ D_t
            · exact Or.inr (Or.inr hDt)
            · exfalso
              have hex_s : recordExcess (arrangedRecords x (reversePerm n s hs p)) ≤ K :=
                le_of_not_gt (by simpa [E_s] using hEs)
              have hex_t : recordExcess (arrangedRecords x (reversePerm n t htn p)) ≤ K :=
                le_of_not_gt (by simpa [E_t] using hEt)
              have hWs_lt : |Ws| < l / 3 := by
                by_contra hnotlt
                exact hDs ⟨hex_s, ⟨b_s, by simpa [Ws] using le_of_not_gt hnotlt⟩⟩
              have hWt_lt : |Wt| < l / 3 := by
                by_contra hnotlt
                exact hDt ⟨hex_t, ⟨b_t, by simpa [Wt] using le_of_not_gt hnotlt⟩⟩
              have hBs_nonneg : 0 ≤ Bs := by
                dsimp [Bs]
                exact windowSum_distanceBias_nonneg x (reversePerm n s hs p) B b_s
              have hBt_nonneg : 0 ≤ Bt := by
                dsimp [Bt]
                exact windowSum_distanceBias_nonneg x (reversePerm n t htn p) B b_t
              have hBs_le : Bs ≤ K / (4 * ((D : ℝ) - 1)) := by
                dsimp [Bs]
                exact windowSum_distanceBias_le x D hD hxD (reversePerm n s hs p) B b_s hex_s
              have hBt_le : Bt ≤ K / (4 * ((D : ℝ) - 1)) := by
                dsimp [Bt]
                exact windowSum_distanceBias_le x D hD hxD (reversePerm n t htn p) B b_t hex_t
              have hEa_le : |Ea| ≤ l / 3 := le_trans hEa hB
              have htri : |Ea + Ws + Wt + Bs + Bt| ≤ |Ea| + |Ws| + |Wt| + Bs + Bt := by
                have h1 := abs_add_le (Ea + Ws + Wt + Bs) Bt
                have h2 := abs_add_le (Ea + Ws + Wt) Bs
                have h3 := abs_add_le (Ea + Ws) Wt
                have h4 := abs_add_le Ea Ws
                have hBs_abs : |Bs| = Bs := abs_of_nonneg hBs_nonneg
                have hBt_abs : |Bt| = Bt := abs_of_nonneg hBt_nonneg
                linarith
              have hdenpos : (0 : ℝ) < (D : ℝ) - 1 := by
                have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
                linarith
              have hsum_den : K / (4 * ((D : ℝ) - 1)) + K / (4 * ((D : ℝ) - 1)) =
                  K / (2 * ((D : ℝ) - 1)) := by
                have hne : (D : ℝ) - 1 ≠ 0 := ne_of_gt hdenpos
                field_simp [hne]
                ring
              have hbound1 : |Ea| + |Ws| + |Wt| + Bs + Bt <
                  l + K / (2 * ((D : ℝ) - 1)) := by
                linarith
              have habs_upper : |Ea + Ws + Wt + Bs + Bt| <
                  l + K / (2 * ((D : ℝ) - 1)) := lt_of_le_of_lt htri hbound1
              linarith
    let T : Set Ω :=
      {q | recordExcess (arrangedRecords x q) ≤ K ∧
        ∃ a b : ℕ, l / 3 ≤ |windowSum B distanceError (arrangedRecords x q) a b|}
    let a72 : ENNReal := ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2)
    have h72nonneg : 0 ≤ 72 * (B : ℝ) * K / l ^ 2 := by
      apply div_nonneg
      · exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg B)) hK
      · exact sq_nonneg l
    have hE_s : μ E_s = μ E := by
      change uniformOn (univ : Set Ω) ((reversePermEquiv n s hs) ⁻¹' E) =
        uniformOn (univ : Set Ω) E
      exact uniformOn_preimage_bijection (reversePermEquiv n s hs) E
    have hE_t : μ E_t = μ E := by
      change uniformOn (univ : Set Ω) ((reversePermEquiv n t htn) ⁻¹' E) =
        uniformOn (univ : Set Ω) E
      exact uniformOn_preimage_bijection (reversePermEquiv n t htn) E
    have hDs_sub : D_s ⊆ (reversePermEquiv n s hs) ⁻¹' T := by
      intro p hp
      rcases hp with ⟨hle, b, hb⟩
      change recordExcess (arrangedRecords x (reversePerm n s hs p)) ≤ K ∧
        ∃ a b : ℕ, l / 3 ≤ |windowSum B distanceError
          (arrangedRecords x (reversePerm n s hs p)) a b|
      exact ⟨hle, 0, b, by simpa using hb⟩
    have hDt_sub : D_t ⊆ (reversePermEquiv n t htn) ⁻¹' T := by
      intro p hp
      rcases hp with ⟨hle, b, hb⟩
      change recordExcess (arrangedRecords x (reversePerm n t htn p)) ≤ K ∧
        ∃ a b : ℕ, l / 3 ≤ |windowSum B distanceError
          (arrangedRecords x (reversePerm n t htn p)) a b|
      exact ⟨hle, 0, b, by simpa using hb⟩
    have hDs : μ D_s ≤ a72 := by
      calc
        μ D_s ≤ μ ((reversePermEquiv n s hs) ⁻¹' T) := measure_mono hDs_sub
        _ = μ T := uniformOn_preimage_bijection (reversePermEquiv n s hs) T
        _ ≤ ENNReal.ofReal (8 * (B : ℝ) * K / (l / 3) ^ 2) := by
              simpa [μ] using
                measure_distanceError_le x hx B K (l := l / 3) (by linarith : 0 < l / 3)
        _ = a72 := by
              dsimp [a72]
              congr 1
              field_simp [ne_of_gt hl]
              ring
    have hDt : μ D_t ≤ a72 := by
      calc
        μ D_t ≤ μ ((reversePermEquiv n t htn) ⁻¹' T) := measure_mono hDt_sub
        _ = μ T := uniformOn_preimage_bijection (reversePermEquiv n t htn) T
        _ ≤ ENNReal.ofReal (8 * (B : ℝ) * K / (l / 3) ^ 2) := by
              simpa [μ] using
                measure_distanceError_le x hx B K (l := l / 3) (by linarith : 0 < l / 3)
        _ = a72 := by
              dsimp [a72]
              congr 1
              field_simp [ne_of_gt hl]
              ring
    have hsum72 : a72 + a72 = ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) := by
      dsimp [a72]
      rw [← ENNReal.ofReal_add h72nonneg h72nonneg]
      congr 1
      field_simp [ne_of_gt hl]
      ring
    have hfinal : μ {p : Ω |
        l + K / (2 * (D - 1)) ≤ |smallDistanceError B (arrangedWord x p) s t|} ≤
        ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) + 2 * μ E := by
      calc
        μ {p : Ω | l + K / (2 * (D - 1)) ≤
            |smallDistanceError B (arrangedWord x p) s t|}
            ≤ μ ((E_s ∪ E_t) ∪ (D_s ∪ D_t)) := measure_mono hsub
        _ ≤ μ (E_s ∪ E_t) + μ (D_s ∪ D_t) := measure_union_le _ _
        _ ≤ (μ E_s + μ E_t) + (μ D_s + μ D_t) :=
              add_le_add (measure_union_le _ _) (measure_union_le _ _)
        _ ≤ (μ E + μ E) + (a72 + a72) := by
              exact add_le_add (add_le_add hE_s.le hE_t.le) (add_le_add hDs hDt)
        _ = (a72 + a72) + (μ E + μ E) := by ac_rfl
        _ = (a72 + a72) + 2 * μ E := by rw [two_mul]
        _ = ENNReal.ofReal (144 * (B : ℝ) * K / l ^ 2) + 2 * μ E := by rw [hsum72]
    simpa [Ω, μ, E] using hfinal

end LevyMaps
