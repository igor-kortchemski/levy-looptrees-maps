module

public import BGW.RandomMaps.LabelledMobileAuxBase
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Sym.Card
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Moments of a uniform label bridge

A uniform integer bridge of length `k` with steps at least `-1` has centred increments, with variance
`2 h (k - h) / (k + 1)` over `h` steps, and moments of the order of powers of `min(h, k - h)`.
-/

@[expose] public section

namespace LevyMaps

open BGW.RandomMaps
open scoped BGW.RandomMaps.LabelBridge

private def dbIncrement {k : ℕ} (b : LabelBridge k) (i : Fin k) : ℕ :=
  Int.toNat (b.value i.succ - b.value i.castSucc + 1)

private def dbIncrementNat {k : ℕ} (b : LabelBridge k) (j : ℕ) : ℕ :=
  if hj : j < k then dbIncrement b ⟨j, hj⟩ else 0

private theorem dbIncrement_cast {k : ℕ} (b : LabelBridge k) (i : Fin k) :
    (dbIncrement b i : ℤ) = b.value i.succ - b.value i.castSucc + 1 := by
  apply Int.toNat_of_nonneg
  have h := b.step i
  omega

private theorem dbValue_eq_prefix {k : ℕ} (b : LabelBridge k) (i : Fin (k + 1)) :
    b.value i = (∑ j ∈ Finset.range i.1, (dbIncrementNat b j : ℤ)) - i.1 := by
  induction i using Fin.induction with
  | zero => simp [b.start]
  | succ i ih =>
    have hiFin : (⟨i.1, i.isLt⟩ : Fin k) = i := rfl
    simp only [Fin.val_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one,
      dbIncrementNat, i.isLt, dite_eq_left, dbIncrement_cast, Fin.val_castSucc,
      hiFin] at *
    omega

private def dbSymCountNat {k : ℕ} (s : Sym (Fin k) k) (j : ℕ) : ℕ :=
  if hj : j < k then s.1.count ⟨j, hj⟩ else 0

private def dbLabelBridgeSym {k : ℕ} (b : LabelBridge k) : Sym (Fin k) k :=
  ⟨∑ i, Multiset.replicate (dbIncrement b i) i, by
    simp only [Multiset.card_sum, Multiset.card_replicate]
    have h := dbValue_eq_prefix b (Fin.last k)
    simp only [Fin.val_last, b.finish] at h
    have hsum : ∑ i ∈ Finset.range k, (dbIncrementNat b i : ℤ) = k := by omega
    calc
      ∑ i : Fin k, dbIncrement b i = ∑ i : Fin k, dbIncrementNat b i.1 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [dbIncrementNat, i.isLt]
      _ = ∑ i ∈ Finset.range k, dbIncrementNat b i :=
        Fin.sum_univ_eq_sum_range (fun i => dbIncrementNat b i) k
      _ = k := by exact_mod_cast hsum⟩

private theorem dbCount_labelBridgeSym {k : ℕ} (b : LabelBridge k) (i : Fin k) :
    (dbLabelBridgeSym b).1.count i = dbIncrement b i := by
  classical
  change (Multiset.count i (∑ j, Multiset.replicate (dbIncrement b j) j)) = _
  rw [Multiset.count_sum']
  simp [Multiset.count_replicate]

private def dbLabelBridgeOfSym {k : ℕ} (s : Sym (Fin k) k) : LabelBridge k where
  value i := (∑ j ∈ Finset.range i.1, (dbSymCountNat s j : ℤ)) - i.1
  start := by simp
  finish := by
    simp only [Fin.val_last, sub_eq_zero]
    norm_cast
    calc
      ∑ j ∈ Finset.range k, dbSymCountNat s j = ∑ j : Fin k, dbSymCountNat s j.1 :=
        (Fin.sum_univ_eq_sum_range (fun j => dbSymCountNat s j) k).symm
      _ = ∑ j : Fin k, s.1.count j := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [dbSymCountNat, i.isLt]
      _ = s.1.card := Multiset.sum_count_eq_card (fun a _ => Finset.mem_univ a)
      _ = k := s.2
  step i := by
    simp only [Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ,
      Nat.cast_add, Nat.cast_one]
    have hi : dbSymCountNat s i.1 = s.1.count i := by simp [dbSymCountNat, i.isLt]
    rw [hi]
    omega

private theorem dbLabelBridge_ext_values {k : ℕ} {b c : LabelBridge k}
    (h : b.value = c.value) : b = c := by
  cases b
  cases c
  cases h
  rfl

private def dbLabelBridgeSymEquiv (k : ℕ) : LabelBridge k ≃ Sym (Fin k) k where
  toFun := dbLabelBridgeSym
  invFun := dbLabelBridgeOfSym
  left_inv b := by
    have hv : (dbLabelBridgeOfSym (dbLabelBridgeSym b)).value = b.value := by
      funext i
      have hvalue (j : ℕ) : dbSymCountNat (dbLabelBridgeSym b) j = dbIncrementNat b j := by
        simp only [dbSymCountNat, dbIncrementNat]
        split_ifs with hj
        · rw [dbCount_labelBridgeSym]
        · rfl
      simp only [dbLabelBridgeOfSym, hvalue]
      exact (dbValue_eq_prefix b i).symm
    exact dbLabelBridge_ext_values hv
  right_inv s := by
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro i
    rw [dbCount_labelBridgeSym]
    change Int.toNat ((dbLabelBridgeOfSym s).value i.succ -
      (dbLabelBridgeOfSym s).value i.castSucc + 1) = s.1.count i
    rw [show (dbLabelBridgeOfSym s).value i.succ - (dbLabelBridgeOfSym s).value i.castSucc + 1 =
        (s.1.count i : ℤ) by
      simp only [dbLabelBridgeOfSym, Fin.val_succ, Fin.val_castSucc, Finset.sum_range_succ,
        Nat.cast_add, Nat.cast_one]
      have hi : dbSymCountNat s i.1 = s.1.count i := by simp [dbSymCountNat, i.isLt]
      rw [hi]
      omega]
    exact Int.toNat_natCast _

/-- Weak compositions of `n` into `m` parts. -/
private abbrev Comp (m n : ℕ) :=
  {c : Fin m → ℕ // ∑ l, c l = n}

private noncomputable def dbSymCompEquiv (m n : ℕ) :
    Sym (Fin m) n ≃ Comp m n where
  toFun s := ⟨fun l => s.1.count l, by
    have h := Multiset.sum_count_eq_card (s := Finset.univ) (m := s.1)
      (fun a _ => Finset.mem_univ a)
    exact h.trans s.2⟩
  invFun c := ⟨∑ l : Fin m, Multiset.replicate (c.1 l) l, by
    simp only [Multiset.card_sum, Multiset.card_replicate]
    exact c.2⟩
  left_inv s := by
    apply Subtype.ext
    apply Multiset.ext.mpr
    intro a
    change Multiset.count a (∑ l : Fin m, Multiset.replicate (s.1.count l) l) = s.1.count a
    rw [Multiset.count_sum']
    simp [Multiset.count_replicate]
  right_inv c := by
    apply Subtype.ext
    funext l
    change Multiset.count l (∑ j : Fin m, Multiset.replicate (c.1 j) j) = c.1 l
    rw [Multiset.count_sum']
    simp [Multiset.count_replicate]

private noncomputable instance dbCompFintype (m n : ℕ) : Fintype (Comp m n) :=
  Fintype.ofEquiv (Sym (Fin m) n) (dbSymCompEquiv m n)

private noncomputable def dbBridgeCompEquiv (k : ℕ) :
    LabelBridge k ≃ Comp k k :=
  (dbLabelBridgeSymEquiv k).trans (dbSymCompEquiv k k)

private lemma dbCard_comp (m n : ℕ) :
    Fintype.card (Comp m n) = Nat.multichoose m n := by
  classical
  rw [← Fintype.card_congr (dbSymCompEquiv m n)]
  rw [Sym.card_sym_eq_multichoose, Fintype.card_fin]

private lemma dbCard_labelBridge_eq_comp (k : ℕ) :
    Fintype.card (LabelBridge k) = Fintype.card (Comp k k) :=
  Fintype.card_congr (dbBridgeCompEquiv k)

private lemma dbCard_labelBridge_choose {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (LabelBridge k) = Nat.choose (2 * k - 1) (k - 1) := by
  rw [← Nat.card_eq_fintype_card]
  exact card_labelBridge hk

private lemma dbValue_increment_eq {k : ℕ} (b : LabelBridge k) {i j : Fin (k + 1)} (hij : i ≤ j) :
    b.value j - b.value i =
      (∑ l ∈ Finset.Ico i.1 j.1, (dbIncrementNat b l : ℤ)) - ((j.1 : ℤ) - i.1) := by
  rw [dbValue_eq_prefix b j, dbValue_eq_prefix b i]
  have hle : i.1 ≤ j.1 := hij
  have hsplit : ∑ l ∈ Finset.range j.1, (dbIncrementNat b l : ℤ) =
      (∑ l ∈ Finset.range i.1, (dbIncrementNat b l : ℤ)) +
        ∑ l ∈ Finset.Ico i.1 j.1, (dbIncrementNat b l : ℤ) := by
    rw [← Finset.sum_range_add_sum_Ico (f := fun l => (dbIncrementNat b l : ℤ)) hle]
  rw [hsplit]
  ring



private noncomputable def dbSplitFin (h k : ℕ) (hk : h ≤ k) :
    Fin k ≃ Fin h ⊕ Fin (k - h) where
  toFun l := if hl : l.1 < h then Sum.inl ⟨l.1, hl⟩ else Sum.inr ⟨l.1 - h, by omega⟩
  invFun s := match s with
    | Sum.inl a => ⟨a.1, by omega⟩
    | Sum.inr b => ⟨h + b.1, by omega⟩
  left_inv l := by
    by_cases hl : l.1 < h
    · simp only [hl, dite_true]
    · have hge : h ≤ l.1 := le_of_not_gt hl
      simp only [hl, dite_false]
      apply Fin.ext
      simp
      omega
  right_inv s := by
    rcases s with a | b
    · have hlt : a.1 < h := a.2
      simp only [hlt, dite_true]
    · have hnot : ¬ (h + b.1 < h) := by omega
      simp only [hnot, dite_false]
      congr 1
      apply Fin.ext
      simp

private lemma dbSum_splitPi (h k : ℕ) (hk : h ≤ k) (c : Fin k → ℕ) :
    (∑ l : Fin k, c l) =
      (∑ a : Fin h, c ((dbSplitFin h k hk).symm (Sum.inl a))) +
        (∑ b : Fin (k - h), c ((dbSplitFin h k hk).symm (Sum.inr b))) := by
  rw [← Equiv.sum_comp (dbSplitFin h k hk).symm (fun l => c l)]
  rw [Fintype.sum_sum_type]

private noncomputable def dbCompSplitEquiv (h k n : ℕ) (hk : h ≤ k) (hn : n ≤ k) :
    {c : Comp k k //
      (∑ a : Fin h, c.1 ((dbSplitFin h k hk).symm (Sum.inl a))) = n} ≃
      Comp h n × Comp (k - h) (k - n) where
  toFun c :=
    (⟨fun a => c.1.1 ((dbSplitFin h k hk).symm (Sum.inl a)), c.2⟩,
     ⟨fun b => c.1.1 ((dbSplitFin h k hk).symm (Sum.inr b)), by
       have hc : (∑ l : Fin k, c.1.1 l) = k := c.1.2
       have hs := dbSum_splitPi h k hk c.1.1
       have hleft : (∑ a : Fin h,
           c.1.1 ((dbSplitFin h k hk).symm (Sum.inl a))) = n := c.2
       have hk_eq : k = n + (∑ b : Fin (k - h),
           c.1.1 ((dbSplitFin h k hk).symm (Sum.inr b))) := by
         calc
           k = (∑ l : Fin k, c.1.1 l) := hc.symm
           _ = (∑ a : Fin h,
               c.1.1 ((dbSplitFin h k hk).symm (Sum.inl a))) +
               (∑ b : Fin (k - h),
                 c.1.1 ((dbSplitFin h k hk).symm (Sum.inr b))) := hs
           _ = n + (∑ b : Fin (k - h),
                 c.1.1 ((dbSplitFin h k hk).symm (Sum.inr b))) := by rw [hleft]
       change (∑ b : Fin (k - h),
           c.1.1 ((dbSplitFin h k hk).symm (Sum.inr b))) = k - n
       omega⟩)
  invFun uv :=
    ⟨⟨fun l => Sum.elim uv.1.1 uv.2.1 (dbSplitFin h k hk l), by
       have hs := dbSum_splitPi h k hk
         (fun l => Sum.elim uv.1.1 uv.2.1 (dbSplitFin h k hk l))
       have hleft : (∑ a : Fin h,
           (Sum.elim uv.1.1 uv.2.1 (dbSplitFin h k hk
             ((dbSplitFin h k hk).symm (Sum.inl a))))) = n := by
         simp [Equiv.apply_symm_apply, uv.1.2]
       have hright : (∑ b : Fin (k - h),
           (Sum.elim uv.1.1 uv.2.1 (dbSplitFin h k hk
             ((dbSplitFin h k hk).symm (Sum.inr b))))) = k - n := by
         simp [Equiv.apply_symm_apply, uv.2.2]
       rw [hs, hleft, hright]
       omega⟩,
     by
       have hleft : (∑ a : Fin h,
           (Sum.elim uv.1.1 uv.2.1 (dbSplitFin h k hk
             ((dbSplitFin h k hk).symm (Sum.inl a))))) = n := by
         simp [Equiv.apply_symm_apply, uv.1.2]
       exact hleft⟩
  left_inv c := by
    apply Subtype.ext
    apply Subtype.ext
    funext l
    change Sum.elim (fun a => c.1.1 ((dbSplitFin h k hk).symm (Sum.inl a)))
      (fun b => c.1.1 ((dbSplitFin h k hk).symm (Sum.inr b))) ((dbSplitFin h k hk) l) =
        c.1.1 l
    cases hl : dbSplitFin h k hk l with
    | inl a =>
        have hsym : (dbSplitFin h k hk).symm (Sum.inl a) = l := by
          rw [← hl, Equiv.symm_apply_apply]
        simp [hsym]
    | inr b =>
        have hsym : (dbSplitFin h k hk).symm (Sum.inr b) = l := by
          rw [← hl, Equiv.symm_apply_apply]
        simp [hsym]
  right_inv uv := by
    rcases uv with ⟨u, v⟩
    apply Prod.ext
    · apply Subtype.ext
      funext a
      simp [Equiv.apply_symm_apply]
    · apply Subtype.ext
      funext b
      simp [Equiv.apply_symm_apply]

private lemma dbCard_blockFiber {h k n : ℕ} (hk : h ≤ k) (hn : n ≤ k) :
    Fintype.card {c : Comp k k //
      (∑ a : Fin h, c.1 ((dbSplitFin h k hk).symm (Sum.inl a))) = n}
      = Nat.multichoose h n * Nat.multichoose (k - h) (k - n) := by
  rw [Fintype.card_congr (dbCompSplitEquiv h k n hk hn), Fintype.card_prod,
    dbCard_comp, dbCard_comp]

private noncomputable def dbCastFinEmb (h k : ℕ) (hk : h ≤ k) : Fin h ↪ Fin k where
  toFun a := ⟨a.1, lt_of_lt_of_le a.2 hk⟩
  inj' := by
    intro a b hab
    have hval : a.1 = b.1 := congrArg (fun x : Fin k => x.1) hab
    exact Fin.ext hval

private noncomputable def dbInitBlock (h k : ℕ) (hk : h ≤ k) : Finset (Fin k) :=
  (Finset.univ : Finset (Fin h)).map (dbCastFinEmb h k hk)

private lemma dbCard_initBlock (h k : ℕ) (hk : h ≤ k) :
    (dbInitBlock h k hk).card = h := by
  simp [dbInitBlock]

private lemma dbSplitFin_symm_inl (h k : ℕ) (hk : h ≤ k) (a : Fin h) :
    (dbSplitFin h k hk).symm (Sum.inl a) = dbCastFinEmb h k hk a := by
  apply Fin.ext
  rfl

private def dbBlockSetSum {k : ℕ} (B : Finset (Fin k)) (c : Comp k k) : ℕ :=
  ∑ l ∈ B, c.1 l

private lemma dbBlockSetSum_initBlock (h k : ℕ) (hk : h ≤ k) (c : Comp k k) :
    dbBlockSetSum (dbInitBlock h k hk) c =
      ∑ a : Fin h, c.1 ((dbSplitFin h k hk).symm (Sum.inl a)) := by
  rw [dbBlockSetSum, dbInitBlock, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a ha
  rw [dbSplitFin_symm_inl]

private noncomputable def dbCompPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    Comp k k ≃ Comp k k where
  toFun c := ⟨fun l => c.1 (σ l), by
    rw [Equiv.sum_comp σ (fun l => c.1 l)]
    exact c.2⟩
  invFun c := ⟨fun l => c.1 (σ.symm l), by
    rw [Equiv.sum_comp σ.symm (fun l => c.1 l)]
    exact c.2⟩
  left_inv c := by
    apply Subtype.ext
    funext l
    simp [Equiv.apply_symm_apply]
  right_inv c := by
    apply Subtype.ext
    funext l
    simp [Equiv.symm_apply_apply]

private lemma dbBlockSetSum_compPerm {k : ℕ} (σ : Equiv.Perm (Fin k))
    (B : Finset (Fin k)) (c : Comp k k) :
    dbBlockSetSum B (dbCompPerm σ c) =
      dbBlockSetSum (B.map σ.toEmbedding) c := by
  rw [dbBlockSetSum, dbBlockSetSum, Finset.sum_map]
  rfl

private lemma dbSum_compPerm {k : ℕ} (σ : Equiv.Perm (Fin k)) (F : Comp k k → ℝ) :
    (∑ c : Comp k k, F c) = ∑ c : Comp k k, F (dbCompPerm σ c) :=
  (Equiv.sum_comp (dbCompPerm σ) F).symm

private noncomputable def dbIntervalEmb {k : ℕ} (i j : Fin (k + 1)) (hij : i ≤ j) :
    Fin (j.1 - i.1) ↪ Fin k where
  toFun t := ⟨i.1 + t.1, by
    have ht := t.2
    have hj := j.2
    have hi := hij
    omega⟩
  inj' := by
    intro a b hab
    apply Fin.ext
    have hval : i.1 + a.1 = i.1 + b.1 := congrArg Fin.val hab
    omega

private noncomputable def dbIntervalBlock {k : ℕ} (i j : Fin (k + 1)) (hij : i ≤ j) :
    Finset (Fin k) :=
  (Finset.univ : Finset (Fin (j.1 - i.1))).map (dbIntervalEmb i j hij)

private lemma dbCard_intervalBlock {k : ℕ} (i j : Fin (k + 1)) (hij : i ≤ j) :
    (dbIntervalBlock i j hij).card = j.1 - i.1 := by
  simp [dbIntervalBlock]

private lemma dbSum_Ico_eq_sum_finInterval {k a c : ℕ} (hac : c ≤ k) (f : Fin k → ℤ) :
    (∑ l ∈ Finset.Ico a c, if h : l < k then f ⟨l, h⟩ else 0) =
      ∑ t : Fin (c - a), f ⟨a + t.1, by
        have ht := t.2
        omega⟩ := by
  symm
  refine Finset.sum_bij (fun t _ => a + t.1) ?_ ?_ ?_ ?_
  · intro t ht
    have ht' := t.2
    rw [Finset.mem_Ico]
    omega
  · intro t₁ _ t₂ _ h
    apply Fin.ext
    omega
  · intro l hl
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hl
    refine ⟨⟨l - a, by omega⟩, Finset.mem_univ _, ?_⟩
    simp
    omega
  · intro t ht
    have hlt : a + t.1 < k := by
      have ht' := t.2
      omega
    simp [hlt]

private lemma dbBridgeCompEquiv_apply {k : ℕ} (b : LabelBridge k) (l : Fin k) :
    (dbBridgeCompEquiv k b).1 l = dbIncrement b l := by
  change (dbLabelBridgeSym b).1.count l = dbIncrement b l
  exact dbCount_labelBridgeSym b l

private lemma dbValue_increment_eq_block {k : ℕ} (b : LabelBridge k)
    {i j : Fin (k + 1)} (hij : i ≤ j) :
    b.value j - b.value i =
      (∑ t : Fin (j.1 - i.1), ((dbBridgeCompEquiv k b).1 (dbIntervalEmb i j hij t) : ℤ)) -
        (j.1 - i.1 : ℕ) := by
  rw [dbValue_increment_eq b hij]
  have hIcoIf :
      (∑ l ∈ Finset.Ico i.1 j.1, (dbIncrementNat b l : ℤ)) =
        ∑ l ∈ Finset.Ico i.1 j.1,
          (if h : l < k then ((dbIncrement b ⟨l, h⟩ : ℕ) : ℤ) else 0) := by
    apply Finset.sum_congr rfl
    intro l hl
    have hk : l < k := lt_of_lt_of_le (Finset.mem_Ico.mp hl).2 (Nat.lt_succ_iff.mp j.2)
    simp [dbIncrementNat, hk]
  have hsumEq :
      (∑ l ∈ Finset.Ico i.1 j.1, (dbIncrementNat b l : ℤ)) =
        ∑ t : Fin (j.1 - i.1),
          ((dbBridgeCompEquiv k b).1 (dbIntervalEmb i j hij t) : ℤ) := by
    rw [hIcoIf]
    rw [dbSum_Ico_eq_sum_finInterval (Nat.lt_succ_iff.mp j.2)
      (fun l => ((dbIncrement b l : ℕ) : ℤ))]
    apply Finset.sum_congr rfl
    intro t ht
    rw [dbBridgeCompEquiv_apply]
    rfl
  have hcastSub : ((j.1 : ℤ) - (i.1 : ℤ)) = ((j.1 - i.1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hij]
  rw [hsumEq, hcastSub]

private lemma dbMultichoose_mul_succ (m n : ℕ) :
    (n + 1) * Nat.multichoose m (n + 1) = m * Nat.multichoose (m + 1) n := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq]
  have h1 : m + (n + 1) - 1 = m + n := by omega
  have h2 : m + 1 + n - 1 = m + n := by omega
  rw [h1, h2]
  calc
    (n + 1) * Nat.choose (m + n) (n + 1)
        = Nat.choose (m + n) n * (m + n - n) := by
          rw [mul_comm]
          exact Nat.choose_succ_right_eq (m + n) n
    _ = m * Nat.choose (m + n) n := by
          rw [show m + n - n = m by omega, mul_comm]

private lemma dbMultichoose_mul_factorial (m n : ℕ) :
    (n + 2) * (n + 1) * Nat.multichoose m (n + 2) =
      m * (m + 1) * Nat.multichoose (m + 2) n := by
  rw [Nat.multichoose_eq, Nat.multichoose_eq]
  have h1 : m + (n + 2) - 1 = m + n + 1 := by omega
  have h2 : m + 2 + n - 1 = m + n + 1 := by omega
  rw [h1, h2]
  calc
    (n + 2) * (n + 1) * Nat.choose (m + n + 1) (n + 2)
        = (n + 1) * (Nat.choose (m + n + 1) (n + 2) * (n + 2)) := by ring
    _ = (n + 1) * (Nat.choose (m + n + 1) (n + 1) * (m + n + 1 - (n + 1))) := by
          rw [Nat.choose_succ_right_eq]
    _ = m * (Nat.choose (m + n + 1) (n + 1) * (n + 1)) := by
          rw [show m + n + 1 - (n + 1) = m by omega]
          ring
    _ = m * (Nat.choose (m + n + 1) n * (m + n + 1 - n)) := by
          rw [Nat.choose_succ_right_eq]
    _ = m * (m + 1) * Nat.choose (m + n + 1) n := by
          rw [show m + n + 1 - n = m + 1 by omega]
          ring

private lemma dbSum_range_mul_multichoose (m N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), j * Nat.multichoose m j) =
      m * Nat.choose (N + m) (m + 1) := by
  rw [Finset.sum_range_succ']
  simp only [zero_mul]
  have hstep : ∀ k : ℕ, (k + 1) * Nat.multichoose m (k + 1) =
      m * Nat.multichoose (m + 1) k := fun k => dbMultichoose_mul_succ m k
  simp_rw [hstep, ← Finset.mul_sum]
  rcases N with _ | N
  · simp
  · rw [Nat.sum_range_multichoose N (m + 1)]
    have harg : N + (m + 1) = N + 1 + m := by omega
    rw [harg]
    simp

private lemma dbSum_range_multichoose_mul_factorial (m N : ℕ) :
    (∑ j ∈ Finset.range (N + 1),
      j * (j - 1) * Nat.multichoose m j) =
      m * (m + 1) * Nat.choose (N + m) (m + 2) := by
  rcases N with _ | _ | r
  · simp [Nat.choose_eq_zero_of_lt (by omega : m < m + 2)]
  · have hzero : Nat.choose (1 + m) (m + 2) = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp [Finset.sum_range_succ, hzero]
  · have hsplit : (∑ j ∈ Finset.range (r + 2 + 1),
        j * (j - 1) * Nat.multichoose m j) =
        ∑ k ∈ Finset.range (r + 1),
          (k + 2) * (k + 2 - 1) * Nat.multichoose m (k + 2) := by
      rw [show r + 2 + 1 = (r + 1 + 1) + 1 by omega]
      rw [Finset.sum_range_succ']
      simp only [zero_mul]
      rw [show r + 1 + 1 = r + 2 by omega]
      rw [Finset.sum_range_succ']
      simp only [Nat.one_mul, Nat.sub_self, zero_mul, zero_add, add_zero]
    rw [hsplit]
    simp_rw [show ∀ k : ℕ, (k + 2) * (k + 2 - 1) * Nat.multichoose m (k + 2) =
        m * (m + 1) * Nat.multichoose (m + 2) k by
      intro k
      have h := dbMultichoose_mul_factorial m k
      simpa [Nat.add_sub_cancel] using h]
    rw [← Finset.mul_sum]
    rw [Nat.sum_range_multichoose r (m + 2)]
    congr 2
    omega

private noncomputable def dbLeftBlockSum (h k : ℕ) (hk : h ≤ k) (c : Comp k k) : ℕ :=
  ∑ a : Fin h, c.1 ((dbSplitFin h k hk).symm (Sum.inl a))

private lemma dbLeftBlockSum_le (h k : ℕ) (hk : h ≤ k) (c : Comp k k) :
    dbLeftBlockSum h k hk c ≤ k := by
  rw [dbLeftBlockSum]
  have hs := dbSum_splitPi h k hk c.1
  have hc : (∑ l : Fin k, c.1 l) = k := c.2
  omega

private lemma dbSum_comp_by_leftBlockSum {h k : ℕ} (hk : h ≤ k) (F : ℕ → ℝ) :
    (∑ c : Comp k k, F (dbLeftBlockSum h k hk c)) =
      ∑ n ∈ Finset.range (k + 1),
        ((Nat.multichoose h n * Nat.multichoose (k - h) (k - n) : ℕ) : ℝ) * F n := by
  classical
  let g : Comp k k → ℕ := dbLeftBlockSum h k hk
  have hmaps : ∀ c ∈ (Finset.univ : Finset (Comp k k)), g c ∈ Finset.range (k + 1) := by
    intro c hc
    rw [Finset.mem_range]
    have hle : g c ≤ k := dbLeftBlockSum_le h k hk c
    omega
  rw [← Finset.sum_fiberwise_of_maps_to' hmaps F]
  apply Finset.sum_congr rfl
  intro n hn
  have hnle : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  have hfiber : Fintype.card {c : Comp k k // g c = n} =
      Nat.multichoose h n * Nat.multichoose (k - h) (k - n) := by
    simpa [g, dbLeftBlockSum] using dbCard_blockFiber (h := h) (k := k) (n := n) hk hnle
  calc
    (∑ c ∈ Finset.univ.filter (fun c => g c = n), F n)
        = ((Finset.univ.filter (fun c => g c = n)).card : ℝ) * F n := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = (Fintype.card {c : Comp k k // g c = n} : ℝ) * F n := by
          rw [← Fintype.card_subtype (fun c : Comp k k => g c = n)]
    _ = ((Nat.multichoose h n * Nat.multichoose (k - h) (k - n) : ℕ) : ℝ) * F n := by
          rw [hfiber]

private lemma dbLeftBlockSum_one (k : ℕ) (hk : 1 ≤ k) (c : Comp k k) :
    dbLeftBlockSum 1 k hk c = c.1 ⟨0, hk⟩ := by
  rw [dbLeftBlockSum]
  rw [Fin.sum_univ_one]
  congr 1

private lemma dbSum_comp_firstCoord (k : ℕ) (hk : 1 ≤ k) :
    (∑ c : Comp k k, (c.1 ⟨0, hk⟩ : ℝ)) = (Fintype.card (Comp k k) : ℝ) := by
  have h := dbSum_comp_by_leftBlockSum (h := 1) (k := k) hk (fun n => (n : ℝ))
  simp_rw [dbLeftBlockSum_one k hk] at h
  rw [h]
  have hrefl :
      (∑ n ∈ Finset.range (k + 1),
        ((Nat.multichoose 1 n * Nat.multichoose (k - 1) (k - n) : ℕ) : ℝ) * (n : ℝ))
        = (∑ j ∈ Finset.range (k + 1),
          ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * ((k - j : ℕ) : ℝ)) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.multichoose_one, one_mul]
    have h1 : k - (k + 1 - 1 - j) = j := by omega
    have h2 : k + 1 - 1 - j = k - j := by omega
    rw [h1, h2]
  rw [hrefl]
  have hsub : ∀ j ∈ Finset.range (k + 1),
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) =
        ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * ((k : ℝ) - j) := by
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.cast_sub hjle]
  rw [Finset.sum_congr rfl hsub]
  have hlin : (∑ j ∈ Finset.range (k + 1),
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * ((k : ℝ) - j)) =
      (∑ j ∈ Finset.range (k + 1),
        ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * (k : ℝ)) -
      ∑ j ∈ Finset.range (k + 1),
        ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * (j : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hlin]
  have hfirst : (∑ j ∈ Finset.range (k + 1),
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * (k : ℝ)) =
      (k : ℝ) * (Nat.choose (k + (k - 1)) (k - 1) : ℝ) := by
    have hsum : (∑ j ∈ Finset.range (k + 1),
        ((Nat.multichoose (k - 1) j : ℕ) : ℝ)) =
        (Nat.choose (k + (k - 1)) (k - 1) : ℝ) := by
      exact_mod_cast (Nat.sum_range_multichoose k (k - 1))
    rw [← Finset.sum_mul, hsum]
    ring
  have hsecond : (∑ j ∈ Finset.range (k + 1),
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * (j : ℝ)) =
      ((k - 1 : ℕ) * Nat.choose (k + (k - 1)) k : ℝ) := by
    rw [Finset.sum_congr rfl (fun j hj => by push_cast; ring :
      ∀ j ∈ Finset.range (k + 1),
        ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * (j : ℝ) =
          ((j * Nat.multichoose (k - 1) j : ℕ) : ℝ))]
    have h := dbSum_range_mul_multichoose (k - 1) k
    rw [show (k - 1) + 1 = k by omega] at h
    exact_mod_cast h
  rw [hfirst, hsecond]
  have hchoose : Nat.choose (k + (k - 1)) (k - 1) = Nat.choose (k + (k - 1)) k := by
    have hsubN : k + (k - 1) - k = k - 1 := by omega
    simpa [hsubN] using (Nat.choose_symm (n := k + (k - 1)) (k := k) (by omega))
  have hcard : (Fintype.card (Comp k k) : ℝ) = (Nat.choose (k + (k - 1)) (k - 1) : ℝ) := by
    rw [dbCard_comp, Nat.multichoose_eq]
    have hN : k + k - 1 = k + (k - 1) := by omega
    rw [hN]
    exact_mod_cast hchoose.symm
  rw [hcard, hchoose]
  have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  rw [hkcast]
  ring

private lemma dbSum_comp_anyCoord (k : ℕ) (hk : 1 ≤ k) (l : Fin k) :
    (∑ c : Comp k k, (c.1 l : ℝ)) = (Fintype.card (Comp k k) : ℝ) := by
  let l0 : Fin k := ⟨0, hk⟩
  have hperm := dbSum_compPerm (k := k) (Equiv.swap l l0)
    (fun c : Comp k k => (c.1 l : ℝ))
  rw [hperm]
  have hval : ∀ c : Comp k k,
      ((dbCompPerm (Equiv.swap l l0) c).1 l : ℝ) = (c.1 l0 : ℝ) := by
    intro c
    simp [dbCompPerm, Equiv.swap_apply_left]
  simp_rw [hval]
  exact dbSum_comp_firstCoord k hk

private lemma dbSum_comp_coord_minus_one (k : ℕ) (hk : 1 ≤ k) (l : Fin k) :
    (∑ c : Comp k k, ((c.1 l : ℝ) - 1)) = 0 := by
  rw [Finset.sum_sub_distrib, dbSum_comp_anyCoord k hk l]
  simp

private lemma dbIncrement_eq_blockSetSum_real {k : ℕ} (b : LabelBridge k)
    {i j : Fin (k + 1)} (hij : i ≤ j) :
    (b.value j : ℝ) - b.value i =
      (dbBlockSetSum (dbIntervalBlock i j hij) (dbBridgeCompEquiv k b) : ℝ) -
        ((j.1 - i.1 : ℕ) : ℝ) := by
  have h := dbValue_increment_eq_block b hij
  have hcast : ((b.value j - b.value i : ℤ) : ℝ) =
      (b.value j : ℝ) - (b.value i : ℝ) := by
    rw [Int.cast_sub]
  have hsum : (((∑ t : Fin (j.1 - i.1),
      ((dbBridgeCompEquiv k b).1 (dbIntervalEmb i j hij t) : ℤ)) : ℤ) : ℝ) =
      (dbBlockSetSum (dbIntervalBlock i j hij) (dbBridgeCompEquiv k b) : ℝ) := by
    rw [Int.cast_sum]
    simp only [Int.cast_natCast]
    rw [dbBlockSetSum, dbIntervalBlock, Nat.cast_sum, Finset.sum_map]
  have hrhs : (((∑ t : Fin (j.1 - i.1),
      ((dbBridgeCompEquiv k b).1 (dbIntervalEmb i j hij t) : ℤ)) -
        (j.1 - i.1 : ℕ) : ℤ) : ℝ) =
      (dbBlockSetSum (dbIntervalBlock i j hij) (dbBridgeCompEquiv k b) : ℝ) -
        ((j.1 - i.1 : ℕ) : ℝ) := by
    rw [Int.cast_sub, hsum]
    simp
  rw [← hcast, h, hrhs]

private lemma dbSum_labelBridge_increment_le {k : ℕ} (hk : 1 ≤ k)
    {i j : Fin (k + 1)} (hij : i ≤ j) :
    (∑ b : LabelBridge k, ((b.value j : ℝ) - b.value i)) = 0 := by
  let h : ℕ := j.1 - i.1
  let B : Finset (Fin k) := dbIntervalBlock i j hij
  have hB : B.card = h := dbCard_intervalBlock i j hij
  have hterm : ∀ b : LabelBridge k,
      (b.value j : ℝ) - b.value i =
        (dbBlockSetSum B (dbBridgeCompEquiv k b) : ℝ) - (h : ℝ) := by
    intro b
    simpa [h, B] using dbIncrement_eq_blockSetSum_real b hij
  simp_rw [hterm]
  rw [Equiv.sum_comp (dbBridgeCompEquiv k)
    (fun c : Comp k k => (dbBlockSetSum B c : ℝ) - (h : ℝ))]
  rw [Finset.sum_sub_distrib]
  have hsumB : (∑ c : Comp k k, (dbBlockSetSum B c : ℝ)) =
      (Fintype.card (Comp k k) : ℝ) * (h : ℝ) := by
    simp only [dbBlockSetSum, Nat.cast_sum]
    rw [Finset.sum_comm]
    have hconst : ∀ l ∈ B, (∑ c : Comp k k, (c.1 l : ℝ)) =
        (Fintype.card (Comp k k) : ℝ) := by
      intro l hl
      exact dbSum_comp_anyCoord k hk l
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hB]
    ring
  have hconst : (∑ c : Comp k k, (h : ℝ)) =
      (Fintype.card (Comp k k) : ℝ) * (h : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [hsumB, hconst, sub_self]

/-- The increments of a uniform label bridge are centred. -/
theorem sum_labelBridge_increment {k : ℕ} (i j : Fin (k + 1)) :
    ∑ b : LabelBridge k, ((b.value j : ℝ) - b.value i) = 0 := by
  by_cases hk0 : k = 0
  · subst k
    have hi : i = 0 := Fin.ext (by omega)
    have hj : j = 0 := Fin.ext (by omega)
    subst hi
    subst hj
    simp
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    rcases le_total i j with hij | hji
    · exact dbSum_labelBridge_increment_le hk hij
    · have hneg : ∀ b : LabelBridge k,
          (b.value j : ℝ) - b.value i = -((b.value i : ℝ) - b.value j) := by
        intro b
        ring
      simp_rw [hneg, Finset.sum_neg_distrib, dbSum_labelBridge_increment_le hk hji, neg_zero]

private lemma dbSum_comp_firstCoord_factorial (k : ℕ) (hk : 1 ≤ k) :
    (∑ c : Comp k k,
      (c.1 ⟨0, hk⟩ : ℝ) * ((c.1 ⟨0, hk⟩ : ℝ) - 1)) =
      (Fintype.card (Comp k k) : ℝ) *
        (2 * ((k : ℝ) - 1) / ((k : ℝ) + 1)) := by
  have h := dbSum_comp_by_leftBlockSum (h := 1) (k := k) hk
    (fun n => (n : ℝ) * ((n : ℝ) - 1))
  simp_rw [dbLeftBlockSum_one k hk] at h
  rw [h]
  have hrefl :
      (∑ n ∈ Finset.range (k + 1),
        ((Nat.multichoose 1 n * Nat.multichoose (k - 1) (k - n) : ℕ) : ℝ) *
          ((n : ℝ) * ((n : ℝ) - 1)))
        = ∑ j ∈ Finset.range (k + 1),
          ((Nat.multichoose (k - 1) j : ℕ) : ℝ) *
            ((((k - j : ℕ) : ℝ) * (((k - j : ℕ) : ℝ) - 1))) := by
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.multichoose_one, one_mul]
    have h1 : k - (k + 1 - 1 - j) = j := by omega
    have h2 : k + 1 - 1 - j = k - j := by omega
    rw [h1, h2]
  rw [hrefl]
  have hsub : ∀ j ∈ Finset.range (k + 1),
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ) *
        ((((k - j : ℕ) : ℝ) * (((k - j : ℕ) : ℝ) - 1))) =
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ) *
        (((k : ℝ) - j) * (((k : ℝ) - j) - 1)) := by
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Nat.cast_sub hjle]
  rw [Finset.sum_congr rfl hsub]
  have hpoly : ∀ j ∈ Finset.range (k + 1),
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ) *
        (((k : ℝ) - j) * (((k : ℝ) - j) - 1)) =
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ) *
          ((k : ℝ) * ((k : ℝ) - 1)) +
        (-(2 * ((k : ℝ) - 1))) *
          (((Nat.multichoose (k - 1) j : ℕ) : ℝ) * (j : ℝ)) +
        ((Nat.multichoose (k - 1) j : ℕ) : ℝ) *
          ((j : ℝ) * ((j : ℝ) - 1)) := by
    intro j hj
    ring
  rw [Finset.sum_congr rfl hpoly]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  set N : ℕ := k + (k - 1)
  have hC0 : (∑ j ∈ Finset.range (k + 1),
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ)) =
      (Nat.choose N (k - 1) : ℝ) := by
    exact_mod_cast Nat.sum_range_multichoose k (k - 1)
  have hC1 : (∑ j ∈ Finset.range (k + 1),
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * (j : ℝ)) =
      (((k - 1) * Nat.choose N k : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (fun j hj => by push_cast; ring :
      ∀ j ∈ Finset.range (k + 1),
        ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * (j : ℝ) =
          ((j * Nat.multichoose (k - 1) j : ℕ) : ℝ))]
    have h := dbSum_range_mul_multichoose (k - 1) k
    rw [show (k - 1) + 1 = k by omega] at h
    exact_mod_cast h
  have hC2 : (∑ j ∈ Finset.range (k + 1),
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ) *
        ((j : ℝ) * ((j : ℝ) - 1))) =
      (((k - 1) * k * Nat.choose N (k + 1) : ℕ) : ℝ) := by
    have hterm : ∀ j ∈ Finset.range (k + 1),
        ((Nat.multichoose (k - 1) j : ℕ) : ℝ) *
          ((j : ℝ) * ((j : ℝ) - 1)) =
        ((j * (j - 1) * Nat.multichoose (k - 1) j : ℕ) : ℝ) := by
      intro j hj
      rcases j with _ | j
      · simp
      · push_cast
        ring
    rw [Finset.sum_congr rfl hterm]
    have h := dbSum_range_multichoose_mul_factorial (k - 1) k
    have hk1 : (k - 1) + 1 = k := by omega
    have hk2 : (k - 1) + 2 = k + 1 := by omega
    rw [hk1, hk2] at h
    dsimp only [N]
    exact_mod_cast h
  have hS1 : (∑ j ∈ Finset.range (k + 1),
      ((Nat.multichoose (k - 1) j : ℕ) : ℝ) *
        ((k : ℝ) * ((k : ℝ) - 1))) =
      (∑ j ∈ Finset.range (k + 1),
        ((Nat.multichoose (k - 1) j : ℕ) : ℝ)) *
        ((k : ℝ) * ((k : ℝ) - 1)) := by
    rw [Finset.sum_mul]
  have hS2 : (∑ j ∈ Finset.range (k + 1),
      (-(2 * ((k : ℝ) - 1))) *
        (((Nat.multichoose (k - 1) j : ℕ) : ℝ) * (j : ℝ))) =
      (-(2 * ((k : ℝ) - 1))) *
        (∑ j ∈ Finset.range (k + 1),
          ((Nat.multichoose (k - 1) j : ℕ) : ℝ) * (j : ℝ)) := by
    rw [Finset.mul_sum]
  rw [hS1, hS2, hC0, hC1, hC2]
  have hchoose : (Nat.choose N k : ℝ) = (Nat.choose N (k - 1) : ℝ) := by
    have hs : Nat.choose N (N - k) = Nat.choose N k := by
      apply Nat.choose_symm
      dsimp [N]
      omega
    have hsubN : N - k = k - 1 := by
      dsimp [N]
      omega
    rw [← hs, hsubN]
  have hratio : (Nat.choose N (k + 1) : ℝ) =
      (Nat.choose N k : ℝ) * ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
    have h := Nat.choose_succ_right_eq N k
    have hNk : N - k = k - 1 := by
      dsimp [N]
      omega
    rw [hNk] at h
    have hcast : (Nat.choose N (k + 1) : ℝ) * ((k : ℝ) + 1) =
        (Nat.choose N k : ℝ) * ((k : ℝ) - 1) := by
      have hkcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub hk]
        norm_num
      rw [← hkcast]
      exact_mod_cast h
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hk1]
    linarith
  have hcard : (Fintype.card (Comp k k) : ℝ) = (Nat.choose N (k - 1) : ℝ) := by
    rw [dbCard_comp, Nat.multichoose_eq]
    have hN : k + k - 1 = N := by dsimp [N]; omega
    rw [hN]
    exact hchoose
  have hKsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    norm_num
  rw [hcard]
  push_cast
  rw [hKsub]
  rw [hratio, hchoose]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1]
  ring

private lemma dbSum_comp_coord_eq_firstCoord {k : ℕ} (hk : 1 ≤ k) (l : Fin k)
    (f : ℕ → ℝ) :
    (∑ c : Comp k k, f (c.1 l)) =
      ∑ c : Comp k k, f (c.1 ⟨0, hk⟩) := by
  let l0 : Fin k := ⟨0, hk⟩
  have hperm := dbSum_compPerm (k := k) (Equiv.swap l l0)
    (fun c : Comp k k => f (c.1 l))
  rw [hperm]
  apply Finset.sum_congr rfl
  intro c hc
  have hval : (dbCompPerm (Equiv.swap l l0) c).1 l = c.1 l0 := by
    simp [dbCompPerm, Equiv.swap_apply_left]
  rw [hval]

private lemma dbSum_comp_coord_sub_sq {k : ℕ} (hk : 1 ≤ k) (l : Fin k) :
    (∑ c : Comp k k, ((c.1 l : ℝ) - 1) ^ 2) =
      ∑ c : Comp k k, ((c.1 ⟨0, hk⟩ : ℝ) - 1) ^ 2 :=
  dbSum_comp_coord_eq_firstCoord hk l (fun n => ((n : ℝ) - 1) ^ 2)

private lemma dbSum_comp_pair_eq_firstPair {k : ℕ} (hk2 : 2 ≤ k)
    {l m : Fin k} (hlm : l ≠ m) (f : ℕ → ℕ → ℝ) :
    (∑ c : Comp k k, f (c.1 l) (c.1 m)) =
      ∑ c : Comp k k, f (c.1 ⟨0, by omega⟩) (c.1 ⟨1, by omega⟩) := by
  let a0 : Fin k := ⟨0, by omega⟩
  let a1 : Fin k := ⟨1, by omega⟩
  have ha : a0 ≠ a1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [a0, a1] at hv
  let F : Fin 2 → Fin k := fun i => if i = 0 then a0 else a1
  let G : Fin 2 → Fin k := fun i => if i = 0 then l else m
  have hF : Function.Injective F := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [F, a0, a1] at hij ⊢
  have hG : Function.Injective G := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [G] at hij ⊢
    · exact absurd hij hlm
    · exact absurd hij hlm.symm
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair F G hF hG
  have hσ0 : σ a0 = l := by simpa [F, G] using hσ 0
  have hσ1 : σ a1 = m := by simpa [F, G] using hσ 1
  have hperm := dbSum_compPerm (k := k) σ
    (fun c : Comp k k => f (c.1 a0) (c.1 a1))
  calc
    (∑ c : Comp k k, f (c.1 l) (c.1 m))
        = ∑ c : Comp k k,
            f ((dbCompPerm σ c).1 a0) ((dbCompPerm σ c).1 a1) := by
          apply Finset.sum_congr rfl
          intro c hc
          have h0 : (dbCompPerm σ c).1 a0 = c.1 l := by simp [dbCompPerm, hσ0]
          have h1 : (dbCompPerm σ c).1 a1 = c.1 m := by simp [dbCompPerm, hσ1]
          rw [h0, h1]
    _ = ∑ c : Comp k k, f (c.1 a0) (c.1 a1) :=
        (dbSum_compPerm σ (fun c : Comp k k => f (c.1 a0) (c.1 a1))).symm

private lemma dbSum_comp_pair_sub_mul {k : ℕ} (hk2 : 2 ≤ k) {l m : Fin k}
    (hlm : l ≠ m) :
    (∑ c : Comp k k, ((c.1 l : ℝ) - 1) * ((c.1 m : ℝ) - 1)) =
      ∑ c : Comp k k,
        ((c.1 ⟨0, by omega⟩ : ℝ) - 1) * ((c.1 ⟨1, by omega⟩ : ℝ) - 1) :=
  dbSum_comp_pair_eq_firstPair hk2 hlm (fun a b => ((a : ℝ) - 1) * ((b : ℝ) - 1))

private lemma dbSum_comp_firstCoord_sub_sq (k : ℕ) (hk : 1 ≤ k) :
    (∑ c : Comp k k, ((c.1 ⟨0, hk⟩ : ℝ) - 1) ^ 2) =
      (Fintype.card (Comp k k) : ℝ) *
        (2 * ((k : ℝ) - 1) / ((k : ℝ) + 1)) := by
  have hfact := dbSum_comp_firstCoord_factorial k hk
  have hpoint : ∀ c : Comp k k, ((c.1 ⟨0, hk⟩ : ℝ) - 1) ^ 2 =
      (c.1 ⟨0, hk⟩ : ℝ) * ((c.1 ⟨0, hk⟩ : ℝ) - 1) -
        ((c.1 ⟨0, hk⟩ : ℝ) - 1) := by
    intro c
    ring
  rw [Finset.sum_congr rfl (fun c _ => hpoint c)]
  rw [Finset.sum_sub_distrib, hfact, dbSum_comp_coord_minus_one k hk ⟨0, hk⟩, sub_zero]

private lemma dbSq_sum_eq_sum_sq_add (k : ℕ) (x : Fin k → ℝ) (hx : (∑ l, x l) = 0) :
    (∑ l, x l ^ 2) + ∑ l, ∑ m ∈ Finset.univ.erase l, x l * x m = 0 := by
  have hmul : (∑ l, x l) * (∑ m, x m) = ∑ l, ∑ m, x l * x m := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finset.mul_sum]
  have hsplit : (∑ l : Fin k, ∑ m : Fin k, x l * x m) =
      (∑ l : Fin k, x l ^ 2) +
        ∑ l : Fin k, ∑ m ∈ Finset.univ.erase l, x l * x m := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    rw [← Finset.add_sum_erase _ (fun m => x l * x m) (Finset.mem_univ l)]
    ring
  rw [← hsplit, ← hmul, hx, zero_mul]

private lemma dbSum_comp_VW_eq_zero (k : ℕ) (hk2 : 2 ≤ k) :
    let a0 : Fin k := ⟨0, by omega⟩
    let a1 : Fin k := ⟨1, by omega⟩
    (k : ℝ) * (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) ^ 2) +
      ((k : ℝ) * ((k : ℝ) - 1)) *
        (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) * ((c.1 a1 : ℝ) - 1)) = 0 := by
  intro a0 a1
  let x : Comp k k → Fin k → ℝ := fun c l => (c.1 l : ℝ) - 1
  have hxsum : ∀ c : Comp k k, (∑ l, x c l) = 0 := by
    intro c
    simp only [x]
    rw [Finset.sum_sub_distrib]
    have hcast : (∑ l : Fin k, (c.1 l : ℝ)) = (k : ℝ) := by
      have hc : (∑ l : Fin k, c.1 l) = k := c.2
      exact_mod_cast hc
    rw [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hsumzero : (∑ c : Comp k k,
      ((∑ l, x c l ^ 2) + ∑ l, ∑ m ∈ Finset.univ.erase l, x c l * x c m)) = 0 := by
    apply Finset.sum_eq_zero
    intro c hc
    exact dbSq_sum_eq_sum_sq_add k (x c) (hxsum c)
  rw [Finset.sum_add_distrib] at hsumzero
  have hA : (∑ c : Comp k k, ∑ l : Fin k, x c l ^ 2) =
      (k : ℝ) * (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) ^ 2) := by
    rw [Finset.sum_comm]
    have hcoord : ∀ l : Fin k, (∑ c : Comp k k, x c l ^ 2) =
        ∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) ^ 2 := by
      intro l
      have h := dbSum_comp_coord_sub_sq (k := k) (by omega) l
      have h0 : (⟨0, by omega⟩ : Fin k) = a0 := rfl
      simpa [x, h0] using h
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have hB : (∑ c : Comp k k, ∑ l : Fin k, ∑ m ∈ Finset.univ.erase l, x c l * x c m) =
      ((k : ℝ) * ((k : ℝ) - 1)) *
        (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) * ((c.1 a1 : ℝ) - 1)) := by
    rw [Finset.sum_comm]
    have houter : ∀ l : Fin k,
        (∑ c : Comp k k, ∑ m ∈ Finset.univ.erase l, x c l * x c m) =
          ((k : ℝ) - 1) *
            (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) * ((c.1 a1 : ℝ) - 1)) := by
      intro l
      rw [Finset.sum_comm]
      have hinner : ∀ m ∈ Finset.univ.erase l,
          (∑ c : Comp k k, x c l * x c m) =
            ∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) * ((c.1 a1 : ℝ) - 1) := by
        intro m hm
        have hml : m ≠ l := (Finset.mem_erase.mp hm).1
        have h := dbSum_comp_pair_sub_mul (k := k) hk2 (l := l) (m := m) hml.symm
        simpa [x] using h
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.univ.erase l).card : ℝ) = (k : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin]
        have : (k : ℝ) - 1 = ((k - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
        rw [this]
      rw [hcard]
    simp_rw [houter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ : Finset (Fin k)).card : ℝ) = (k : ℝ) := by
      rw [Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    ring
  rw [hA, hB] at hsumzero
  exact hsumzero

private lemma dbSum_comp_V_eq (k : ℕ) (hk2 : 2 ≤ k) :
    let a0 : Fin k := ⟨0, by omega⟩
    (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) ^ 2) =
      (Fintype.card (Comp k k) : ℝ) *
        (2 * ((k : ℝ) - 1) / ((k : ℝ) + 1)) := by
  intro a0
  have h := dbSum_comp_firstCoord_sub_sq k (by omega)
  have h0 : (⟨0, by omega⟩ : Fin k) = a0 := rfl
  simpa [h0] using h

private lemma dbSum_comp_VW (k : ℕ) (hk2 : 2 ≤ k) :
    let a0 : Fin k := ⟨0, by omega⟩
    let a1 : Fin k := ⟨1, by omega⟩
    (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) ^ 2) +
      ((k : ℝ) - 1) *
        (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) * ((c.1 a1 : ℝ) - 1)) = 0 := by
  intro a0 a1
  have h := dbSum_comp_VW_eq_zero k hk2
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have h' : (k : ℝ) * ((∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) ^ 2) +
      ((k : ℝ) - 1) * (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) * ((c.1 a1 : ℝ) - 1))) = 0 := by
    nlinarith [h]
  exact (mul_eq_zero.mp h').resolve_left hkpos.ne'

private lemma dbSum_comp_block_sq (k h : ℕ) (hk2 : 2 ≤ k)
    (B : Finset (Fin k)) (hB : B.card = h) :
    (∑ c : Comp k k, (∑ l ∈ B, ((c.1 l : ℝ) - 1)) ^ 2) =
      (Fintype.card (Comp k k) : ℝ) *
        (2 * (h : ℝ) * ((k : ℝ) - (h : ℝ)) / ((k : ℝ) + 1)) := by
  let a0 : Fin k := ⟨0, by omega⟩
  let a1 : Fin k := ⟨1, by omega⟩
  let x : Comp k k → Fin k → ℝ := fun c l => (c.1 l : ℝ) - 1
  have hpoint : ∀ c : Comp k k,
      (∑ l ∈ B, x c l) ^ 2 =
        (∑ l ∈ B, x c l ^ 2) +
          ∑ l ∈ B, ∑ m ∈ B.erase l, x c l * x c m := by
    intro c
    have hmul : (∑ l ∈ B, x c l) * (∑ m ∈ B, x c m) =
        ∑ l ∈ B, ∑ m ∈ B, x c l * x c m := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro l hl
      rw [Finset.mul_sum]
    rw [sq, hmul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l hl
    rw [← Finset.add_sum_erase _ (fun m => x c l * x c m) hl]
    ring
  rw [Finset.sum_congr rfl (fun c _ => hpoint c)]
  rw [Finset.sum_add_distrib]
  have hV : (∑ c : Comp k k, ∑ l ∈ B, x c l ^ 2) =
      (h : ℝ) * (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) ^ 2) := by
    rw [Finset.sum_comm]
    have hcoord : ∀ l ∈ B, (∑ c : Comp k k, x c l ^ 2) =
        ∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) ^ 2 := by
      intro l hl
      have h := dbSum_comp_coord_sub_sq (k := k) (by omega) l
      have h0 : (⟨0, by omega⟩ : Fin k) = a0 := rfl
      simpa [x, h0] using h
    rw [Finset.sum_congr rfl hcoord, Finset.sum_const, nsmul_eq_mul, hB]
  have hW : (∑ c : Comp k k, ∑ l ∈ B, ∑ m ∈ B.erase l, x c l * x c m) =
      ((h : ℝ) * ((h : ℝ) - 1)) *
        (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) * ((c.1 a1 : ℝ) - 1)) := by
    rw [Finset.sum_comm]
    have houter : ∀ l ∈ B,
        (∑ c : Comp k k, ∑ m ∈ B.erase l, x c l * x c m) =
          ((h : ℝ) - 1) *
            (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) * ((c.1 a1 : ℝ) - 1)) := by
      intro l hl
      rw [Finset.sum_comm]
      have hinner : ∀ m ∈ B.erase l,
          (∑ c : Comp k k, x c l * x c m) =
            ∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) * ((c.1 a1 : ℝ) - 1) := by
        intro m hm
        have hml : m ≠ l := (Finset.mem_erase.mp hm).1
        have h := dbSum_comp_pair_sub_mul (k := k) hk2 (l := l) (m := m) hml.symm
        simpa [x] using h
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((B.erase l).card : ℝ) = (h : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hl, hB]
        have hk1 : (1 : ℕ) ≤ h := by
          rw [← hB]
          exact Finset.card_pos.mpr ⟨l, hl⟩
        rw [Nat.cast_sub hk1]
        norm_num
      rw [hcard]
    rw [Finset.sum_congr rfl houter, Finset.sum_const, nsmul_eq_mul, hB]
    ring
  rw [hV, hW]
  have hv := dbSum_comp_V_eq k hk2
  have hvw := dbSum_comp_VW k hk2
  have hk1ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    nlinarith
  have hVval : (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) ^ 2) =
      (Fintype.card (Comp k k) : ℝ) *
        (2 * ((k : ℝ) - 1) / ((k : ℝ) + 1)) := hv
  have hWval : (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) * ((c.1 a1 : ℝ) - 1)) =
      -((Fintype.card (Comp k k) : ℝ) *
        (2 * ((k : ℝ) - 1) / ((k : ℝ) + 1))) / ((k : ℝ) - 1) := by
    have hw : (∑ c : Comp k k, ((c.1 a0 : ℝ) - 1) ^ 2) +
        ((k : ℝ) - 1) * (∑ c : Comp k k,
          ((c.1 a0 : ℝ) - 1) * ((c.1 a1 : ℝ) - 1)) = 0 := hvw
    rw [hVval] at hw
    rw [eq_div_iff hk1ne]
    linarith
  rw [hVval, hWval]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1, hk1ne]
  ring

/-- The increment of a uniform label bridge of length `k` over `h` steps has variance
`2 h (k - h) / (k + 1)`. -/
theorem sum_labelBridge_increment_sq {k : ℕ} {i j : Fin (k + 1)} (hij : i ≤ j) :
    ∑ b : LabelBridge k, ((b.value j : ℝ) - b.value i) ^ 2 =
      Fintype.card (LabelBridge k) *
        (2 * ((j : ℝ) - i) * (k - ((j : ℝ) - i)) / (k + 1)) := by
  by_cases hk2 : 2 ≤ k
  · let h : ℕ := j.1 - i.1
    let B : Finset (Fin k) := dbIntervalBlock i j hij
    have hB : B.card = h := dbCard_intervalBlock i j hij
    have hj_cast : (j : ℝ) = (j.1 : ℝ) := rfl
    have hi_cast : (i : ℝ) = (i.1 : ℝ) := rfl
    have hh_cast : (h : ℝ) = (j : ℝ) - i := by
      rw [hj_cast, hi_cast]
      rw [Nat.cast_sub hij]
    have hterm : ∀ b : LabelBridge k,
        (b.value j : ℝ) - b.value i =
          ∑ l ∈ B, (((dbBridgeCompEquiv k b).1 l : ℝ) - 1) := by
      intro b
      have h1 := dbIncrement_eq_blockSetSum_real b hij
      have h2 : (dbBlockSetSum B (dbBridgeCompEquiv k b) : ℝ) - (h : ℝ) =
          ∑ l ∈ B, (((dbBridgeCompEquiv k b).1 l : ℝ) - 1) := by
        have hones : (h : ℝ) = ∑ l ∈ B, (1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, hB]
          simp
        simp only [dbBlockSetSum, Nat.cast_sum]
        rw [hones, ← Finset.sum_sub_distrib]
      simpa [h, B] using h1.trans h2
    simp_rw [hterm]
    rw [Equiv.sum_comp (dbBridgeCompEquiv k)
      (fun c : Comp k k => (∑ l ∈ B, ((c.1 l : ℝ) - 1)) ^ 2)]
    rw [dbSum_comp_block_sq k h hk2 B hB]
    rw [dbCard_labelBridge_eq_comp k]
    rw [hh_cast]
  · have hk01 : k = 0 ∨ k = 1 := by omega
    rcases hk01 with rfl | rfl
    · have hi : i = 0 := Fin.ext (by omega)
      have hj : j = 0 := Fin.ext (by omega)
      subst hi
      subst hj
      simp
    · have hstart : ∀ x : LabelBridge 1, x.value 0 = 0 := fun x => x.start
      have hfin : ∀ x : LabelBridge 1, x.value 1 = 0 := fun x => by simpa using x.finish
      fin_cases i
      all_goals fin_cases j
      all_goals simp [hstart, hfin] at hij ⊢

private lemma dbCentralBinom_mul_sqrt_le (m : ℕ) :
    (Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1) ≤ (4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    simp only [Nat.cast_add, Nat.cast_one]
    have hrel : (Nat.centralBinom (m + 1) : ℝ) * ((m : ℝ) + 1) =
        (4 * (m : ℝ) + 2) * (Nat.centralBinom m : ℝ) := by
      have h := Nat.succ_mul_centralBinom_succ m
      have hcast : (((m + 1) * Nat.centralBinom (m + 1) : ℕ) : ℝ) =
          ((2 * (2 * m + 1) * Nat.centralBinom m : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast at hcast
      nlinarith
    have hsquare : ((Nat.centralBinom (m + 1) : ℝ) * Real.sqrt (2 * ((m : ℝ) + 1) + 1)) ^ 2 ≤
        ((4 : ℝ) ^ (m + 1)) ^ 2 := by
      have hX : (Nat.centralBinom m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) ≤
          ((4 : ℝ) ^ m) ^ 2 := by
        have := (sq_le_sq₀
          (by positivity : 0 ≤ (Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1))
          (by positivity : 0 ≤ (4 : ℝ) ^ m)).mpr ih
        have hsq : ((Nat.centralBinom m : ℝ) * Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 =
            (Nat.centralBinom m : ℝ) ^ 2 * (2 * (m : ℝ) + 1) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        rwa [hsq] at this
      have hstep : (Nat.centralBinom (m + 1) : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2 =
          (4 * (m : ℝ) + 2) ^ 2 * (Nat.centralBinom m : ℝ) ^ 2 := by
        have h := congrArg (fun t : ℝ => t ^ 2) hrel
        nlinarith [h]
      have hmul : (Nat.centralBinom (m + 1) : ℝ) ^ 2 * (2 * (m : ℝ) + 3) *
            ((m : ℝ) + 1) ^ 2 ≤ ((4 : ℝ) ^ (m + 1)) ^ 2 * ((m : ℝ) + 1) ^ 2 := by
        calc
          (Nat.centralBinom (m + 1) : ℝ) ^ 2 * (2 * (m : ℝ) + 3) * ((m : ℝ) + 1) ^ 2
              = ((Nat.centralBinom (m + 1) : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) *
                  (2 * (m : ℝ) + 3) := by ring
          _ = ((4 * (m : ℝ) + 2) ^ 2 * (Nat.centralBinom m : ℝ) ^ 2) *
                  (2 * (m : ℝ) + 3) := by rw [hstep]
          _ = 4 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) *
                  ((Nat.centralBinom m : ℝ) ^ 2 * (2 * (m : ℝ) + 1)) := by ring
          _ ≤ 4 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) * ((4 : ℝ) ^ m) ^ 2 := by
                    apply mul_le_mul_of_nonneg_left hX
                    positivity
          _ ≤ 16 * ((m : ℝ) + 1) ^ 2 * ((4 : ℝ) ^ m) ^ 2 := by
                    have hcoef : 4 * (2 * (m : ℝ) + 1) * (2 * (m : ℝ) + 3) ≤
                        16 * ((m : ℝ) + 1) ^ 2 := by nlinarith
                    exact mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = ((4 : ℝ) ^ (m + 1)) ^ 2 * ((m : ℝ) + 1) ^ 2 := by
                    rw [pow_succ]
                    ring
      have harg : 2 * ((m : ℝ) + 1) + 1 = 2 * (m : ℝ) + 3 := by ring
      rw [harg, mul_pow, Real.sq_sqrt (by positivity)]
      exact le_of_mul_le_mul_right hmul (by positivity)
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsquare

private lemma dbFour_pow_le_sqrt_centralBinom (m : ℕ) (hm : 1 ≤ m) :
    (4 : ℝ) ^ m ≤ 2 * Real.sqrt (m : ℝ) * (Nat.centralBinom m : ℝ) := by
  induction m, hm using Nat.le_induction with
  | base =>
      norm_num [Nat.centralBinom]
  | succ m hm ih =>
      simp only [Nat.cast_add, Nat.cast_one]
      have hrel : (Nat.centralBinom (m + 1) : ℝ) * ((m : ℝ) + 1) =
          (4 * (m : ℝ) + 2) * (Nat.centralBinom m : ℝ) := by
        have h := Nat.succ_mul_centralBinom_succ m
        have hcast : (((m + 1) * Nat.centralBinom (m + 1) : ℕ) : ℝ) =
            ((2 * (2 * m + 1) * Nat.centralBinom m : ℕ) : ℝ) := by
          exact_mod_cast h
        push_cast at hcast
        nlinarith
      have hsqrt_le : 2 * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) ≤ 2 * (m : ℝ) + 1 := by
        have hsq : (2 * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1))) ^ 2 ≤
            (2 * (m : ℝ) + 1) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      have hsqrt_mul : Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1) =
          Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) := by
        rw [Real.sqrt_mul (by positivity)]
      have hle : (4 : ℝ) ^ (m + 1) * Real.sqrt ((m : ℝ) + 1) ≤
          4 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
        calc
          (4 : ℝ) ^ (m + 1) * Real.sqrt ((m : ℝ) + 1)
              = 4 * (4 : ℝ) ^ m * Real.sqrt ((m : ℝ) + 1) := by
                    rw [pow_succ]
                    ring
          _ ≤ 4 * (2 * Real.sqrt (m : ℝ) * (Nat.centralBinom m : ℝ)) *
                Real.sqrt ((m : ℝ) + 1) := by
                  have := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 4)
                  exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
          _ = 8 * (Real.sqrt (m : ℝ) * Real.sqrt ((m : ℝ) + 1)) *
                (Nat.centralBinom m : ℝ) := by ring
          _ = 8 * Real.sqrt ((m : ℝ) * ((m : ℝ) + 1)) * (Nat.centralBinom m : ℝ) := by
                rw [hsqrt_mul]
          _ ≤ 4 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
                  have hC : 0 ≤ (Nat.centralBinom m : ℝ) := by positivity
                  have := mul_le_mul_of_nonneg_right hsqrt_le hC
                  nlinarith
      have hsq_succ : Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1) = (m : ℝ) + 1 := by
        rw [← sq, Real.sq_sqrt (by positivity)]
      have hR : (2 * Real.sqrt ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ)) *
            Real.sqrt ((m : ℝ) + 1) =
          4 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
        calc
          (2 * Real.sqrt ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ)) *
              Real.sqrt ((m : ℝ) + 1)
              = 2 * (Real.sqrt ((m : ℝ) + 1) * Real.sqrt ((m : ℝ) + 1)) *
                  (Nat.centralBinom (m + 1) : ℝ) := by ring
          _ = 2 * (Nat.centralBinom (m + 1) : ℝ) * ((m : ℝ) + 1) := by
                rw [hsq_succ]
                ring
          _ = 2 * ((Nat.centralBinom (m + 1) : ℝ) * ((m : ℝ) + 1)) := by ring
          _ = 2 * ((4 * (m : ℝ) + 2) * (Nat.centralBinom m : ℝ)) := by rw [hrel]
          _ = 4 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by ring
      have htarget : (4 : ℝ) ^ (m + 1) * Real.sqrt ((m : ℝ) + 1) ≤
          (2 * Real.sqrt ((m : ℝ) + 1) * (Nat.centralBinom (m + 1) : ℝ)) *
            Real.sqrt ((m : ℝ) + 1) := by
        rw [hR]
        exact hle
      have hpos : 0 < Real.sqrt ((m : ℝ) + 1) := by
        apply Real.sqrt_pos.mpr
        positivity
      exact (mul_le_mul_iff_left₀ hpos).mp htarget

private lemma dbChoose_le_two_pow_div_sqrt (m k : ℕ) (hm : 1 ≤ m) :
    (Nat.choose m k : ℝ) ≤ 2 * (2 : ℝ) ^ m / Real.sqrt (m : ℝ) := by
  let j : ℕ := (m + 1) / 2
  have hmj : m ≤ 2 * j := by
    dsimp [j]
    omega
  have hchoose_nat : Nat.choose m k ≤ Nat.centralBinom j := by
    by_cases hk : k ≤ m
    · exact (Nat.choose_le_choose k hmj).trans (Nat.choose_le_centralBinom k j)
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hk)]
      exact Nat.zero_le _
  have hCj : (Nat.choose m k : ℝ) ≤ (Nat.centralBinom j : ℝ) := by
    exact_mod_cast hchoose_nat
  have hsqrt_m_le : Real.sqrt (m : ℝ) ≤ Real.sqrt (2 * (j : ℝ) + 1) := by
    apply Real.sqrt_le_sqrt
    have : m ≤ 2 * j + 1 := by omega
    exact_mod_cast this
  have h4 : (4 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ m := by
    have h4pow : (4 : ℝ) ^ j = (2 : ℝ) ^ (2 * j) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    rw [h4pow]
    calc
      (2 : ℝ) ^ (2 * j) ≤ (2 : ℝ) ^ (m + 1) := by
        apply pow_le_pow_right₀ (by norm_num)
        omega
      _ = 2 * (2 : ℝ) ^ m := by
        rw [pow_succ]
        ring
  have hmul : (Nat.choose m k : ℝ) * Real.sqrt (m : ℝ) ≤ 2 * (2 : ℝ) ^ m := by
    calc
      (Nat.choose m k : ℝ) * Real.sqrt (m : ℝ)
          ≤ (Nat.centralBinom j : ℝ) * Real.sqrt (m : ℝ) :=
            mul_le_mul_of_nonneg_right hCj (Real.sqrt_nonneg _)
      _ ≤ (Nat.centralBinom j : ℝ) * Real.sqrt (2 * (j : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hsqrt_m_le (by positivity)
      _ ≤ (4 : ℝ) ^ j := dbCentralBinom_mul_sqrt_le j
      _ ≤ 2 * (2 : ℝ) ^ m := h4
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (show 0 < m by omega)
  exact (le_div_iff₀ hsqrt_pos).mpr hmul


private lemma dbSum_comp_by_blockSum {k h : ℕ} (B : Finset (Fin k)) (hB : B.card = h)
    (F : ℕ → ℝ) :
    (∑ c : Comp k k, F (dbBlockSetSum B c)) =
      ∑ n ∈ Finset.range (k + 1),
        ((Nat.multichoose h n * Nat.multichoose (k - h) (k - n) : ℕ) : ℝ) * F n := by
  have hk : h ≤ k := by
    rw [← hB]
    simpa using Finset.card_le_univ B
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq (dbInitBlock h k hk) B
    (by rw [dbCard_initBlock, hB])
  calc
    (∑ c : Comp k k, F (dbBlockSetSum B c))
      = ∑ c : Comp k k, F (dbBlockSetSum (dbInitBlock h k hk) (dbCompPerm σ c)) := by
          apply Finset.sum_congr rfl
          intro c hc
          congr 1
          rw [dbBlockSetSum_compPerm, hσ]
    _ = ∑ c : Comp k k, F (dbBlockSetSum (dbInitBlock h k hk) c) :=
          (dbSum_compPerm σ
            (fun c : Comp k k => F (dbBlockSetSum (dbInitBlock h k hk) c))).symm
    _ = ∑ c : Comp k k, F (dbLeftBlockSum h k hk c) := by
          apply Finset.sum_congr rfl
          intro c hc
          change F (dbBlockSetSum (dbInitBlock h k hk) c) =
            F (∑ a : Fin h, c.1 ((dbSplitFin h k hk).symm (Sum.inl a)))
          rw [dbBlockSetSum_initBlock]
    _ = ∑ n ∈ Finset.range (k + 1),
        ((Nat.multichoose h n * Nat.multichoose (k - h) (k - n) : ℕ) : ℝ) * F n :=
          dbSum_comp_by_leftBlockSum hk F

private noncomputable def dbG (r n : ℕ) : ℝ :=
  (Nat.multichoose r n : ℝ) / (2 : ℝ) ^ (n + r)

private lemma dbG_nonneg (r n : ℕ) : 0 ≤ dbG r n := by
  unfold dbG
  positivity

private lemma dbG_le (r n : ℕ) (hr : 1 ≤ r) :
    dbG r n ≤ 2 / Real.sqrt (r : ℝ) := by
  by_cases hr1 : r = 1
  · subst r
    unfold dbG
    rw [Nat.multichoose_one, Nat.cast_one]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
      have : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
      calc
        (2 : ℝ) = 2 ^ 1 := by ring
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) this
    have hhalf : (1 : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) hpow
    calc
      (1 : ℝ) / (2 : ℝ) ^ (n + 1) ≤ 1 / 2 := hhalf
      _ ≤ 2 / Real.sqrt (1 : ℝ) := by norm_num [Real.sqrt_one]
  · have hr2 : 2 ≤ r := by omega
    set m : ℕ := n + r - 1 with hm_def
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hm_eq : n + r = m + 1 := by dsimp [m]; omega
    have hchoose := dbChoose_le_two_pow_div_sqrt m n hm1
    have hcalc : dbG r n = (Nat.choose m n : ℝ) / (2 : ℝ) ^ (m + 1) := by
      unfold dbG
      rw [Nat.multichoose_eq]
      have hm : r + n - 1 = m := by dsimp [m]; omega
      rw [hm, hm_eq]
    rw [hcalc]
    have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by
      rw [pow_succ]
      ring
    have hdiv : (Nat.choose m n : ℝ) / (2 : ℝ) ^ (m + 1) ≤
        (2 * (2 : ℝ) ^ m / Real.sqrt (m : ℝ)) / (2 : ℝ) ^ (m + 1) := by
      exact div_le_div_of_nonneg_right hchoose (by positivity)
    have hsimpl : (2 * (2 : ℝ) ^ m / Real.sqrt (m : ℝ)) / (2 : ℝ) ^ (m + 1) =
        1 / Real.sqrt (m : ℝ) := by
      rw [hpow]
      field_simp [show (2 : ℝ) ≠ 0 by norm_num]
    have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast (show 0 < m by omega)
    have hsqrt_r_pos : 0 < Real.sqrt (r : ℝ) := by
      apply Real.sqrt_pos.mpr
      exact_mod_cast (show 0 < r by omega)
    have hr_le : (r : ℝ) ≤ 2 * (m : ℝ) := by
      have : r ≤ 2 * m := by dsimp [m]; omega
      exact_mod_cast this
    have hsqrt_r_le : Real.sqrt (r : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
      calc
        Real.sqrt (r : ℝ) ≤ Real.sqrt (2 * (m : ℝ)) := Real.sqrt_le_sqrt hr_le
        _ ≤ Real.sqrt (4 * (m : ℝ)) := by
              apply Real.sqrt_le_sqrt
              have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := by positivity
              linarith
        _ = 2 * Real.sqrt (m : ℝ) := by
              rw [show (4 : ℝ) * (m : ℝ) = (2 : ℝ) ^ 2 * (m : ℝ) by norm_num,
                Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hinv : 1 / Real.sqrt (m : ℝ) ≤ 2 / Real.sqrt (r : ℝ) := by
      rw [div_le_div_iff₀ hsqrt_m_pos hsqrt_r_pos]
      nlinarith [hsqrt_r_le]
    calc
      (Nat.choose m n : ℝ) / (2 : ℝ) ^ (m + 1)
          ≤ (2 * (2 : ℝ) ^ m / Real.sqrt (m : ℝ)) / (2 : ℝ) ^ (m + 1) := hdiv
      _ = 1 / Real.sqrt (m : ℝ) := hsimpl
      _ ≤ 2 / Real.sqrt (r : ℝ) := hinv

private lemma dbCentralBinom_eq_two_mul_choose (k : ℕ) (hk : 1 ≤ k) :
    Nat.centralBinom k = 2 * Nat.choose (2 * k - 1) k := by
  change Nat.choose (2 * k) k = 2 * Nat.choose (2 * k - 1) k
  have h := Nat.choose_succ_succ (2 * k - 1) (k - 1)
  have h2k1 : (2 * k - 1) + 1 = 2 * k := by omega
  have hk1 : (k - 1) + 1 = k := by omega
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, h2k1, hk1] at h
  rw [h]
  have hsym : Nat.choose (2 * k - 1) (k - 1) = Nat.choose (2 * k - 1) k := by
    have h2 := Nat.choose_symm (n := 2 * k - 1) (k := k) (by omega)
    simpa [show 2 * k - 1 - k = k - 1 by omega] using h2
  rw [hsym]
  ring

private lemma dbG_diag_ge (k : ℕ) (hk : 1 ≤ k) :
    1 / (4 * Real.sqrt (k : ℝ)) ≤ dbG k k := by
  have hcentral := dbCentralBinom_eq_two_mul_choose k hk
  have hfour := dbFour_pow_le_sqrt_centralBinom k hk
  have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (show 0 < k by omega)
  have hmain : 1 / (4 * Real.sqrt (k : ℝ)) ≤
      (Nat.centralBinom k : ℝ) / (2 * (4 : ℝ) ^ k) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hfour]
  have hdbG : dbG k k = (Nat.centralBinom k : ℝ) / (2 * (4 : ℝ) ^ k) := by
    unfold dbG
    rw [Nat.multichoose_eq]
    have hchoose : Nat.choose (k + k - 1) k = Nat.choose (2 * k - 1) k := by
      congr 1
      omega
    rw [hchoose, show k + k = 2 * k by omega]
    have hpow : (2 : ℝ) ^ (2 * k) = (4 : ℝ) ^ k := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, pow_mul]
    have hC : (Nat.centralBinom k : ℝ) = 2 * (Nat.choose (2 * k - 1) k : ℝ) := by
      exact_mod_cast hcentral
    rw [hpow, hC]
    field_simp [show (2 : ℝ) ≠ 0 by norm_num]
  rw [hdbG]
  exact hmain



private lemma dbExp_quarter_lt_two : Real.exp (1 / 4 : ℝ) < 2 := by
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h := Real.exp_lt_exp.mpr hlog
  rwa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h

private lemma dbExpRatio_le (μ : ℝ) (hμ : |μ| ≤ 1 / 4) :
    Real.exp (-μ) / (2 - Real.exp μ) ≤ Real.exp (16 * μ ^ 2) := by
  have hμ_le : μ ≤ 1 / 4 := (abs_le.mp hμ).2
  have hexp_le : Real.exp μ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hμ_le
  have hden_pos : 0 < 2 - Real.exp μ := by linarith [dbExp_quarter_lt_two]
  -- Bound |exp μ - 1| ≤ 2 |μ|.
  have hexp_upper : Real.exp μ ≤ 1 / (1 - μ) := by
    have h1 : 1 - μ ≤ Real.exp (-μ) := by
      have := Real.add_one_le_exp (-μ)
      linarith
    have hpos : 0 < 1 - μ := by linarith
    have h := one_div_le_one_div_of_le hpos h1
    simpa [one_div, Real.exp_neg] using h
  have hbound : |Real.exp μ - 1| ≤ 2 * |μ| := by
    rcases le_or_gt 0 μ with hμ0 | hμneg
    · have hmuabs : |μ| = μ := abs_of_nonneg hμ0
      have hone : 1 ≤ Real.exp μ := Real.one_le_exp_iff.mpr hμ0
      rw [hmuabs, abs_of_nonneg (by linarith)]
      have h1m : 0 < 1 - μ := by linarith
      have hcalc : Real.exp μ - 1 ≤ μ / (1 - μ) := by
        have := hexp_upper
        have heq : 1 / (1 - μ) - 1 = μ / (1 - μ) := by
          field_simp [h1m.ne']
          ring
        linarith
      have hle : μ / (1 - μ) ≤ 2 * μ := by
        rw [div_le_iff₀ h1m]
        nlinarith [hμ_le, hμ0]
      linarith
    · have hmuabs : |μ| = -μ := abs_of_neg hμneg
      have hexp_le_one : Real.exp μ ≤ 1 := by
        simpa using Real.exp_le_exp.mpr hμneg.le
      have habs : |Real.exp μ - 1| = 1 - Real.exp μ := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [hmuabs, habs]
      have hlow : 1 + μ ≤ Real.exp μ := by
        have := Real.add_one_le_exp μ
        linarith
      nlinarith
  have hu : (Real.exp μ - 1) ^ 2 ≤ 4 * μ ^ 2 := by
    have hsq : |Real.exp μ - 1| ^ 2 ≤ (2 * |μ|) ^ 2 :=
      (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hbound
    have hleft : |Real.exp μ - 1| ^ 2 = (Real.exp μ - 1) ^ 2 := by rw [sq_abs]
    have hright : (2 * |μ|) ^ 2 = 4 * μ ^ 2 := by
      rw [mul_pow, sq_abs]
      norm_num
    rwa [hleft, hright] at hsq
  have hμ_sq : μ ^ 2 ≤ 1 / 16 := by
    have h := (sq_le_sq₀ (abs_nonneg μ) (by norm_num : (0 : ℝ) ≤ 1 / 4)).mpr hμ
    rw [sq_abs] at h
    norm_num at h
    exact h
  have h1u : 0 < 1 - (Real.exp μ - 1) ^ 2 := by nlinarith [hu, hμ_sq]
  have hratio_eq : Real.exp (-μ) / (2 - Real.exp μ) =
      1 / (1 - (Real.exp μ - 1) ^ 2) := by
    have hfactor : 2 - Real.exp μ =
        Real.exp (-μ) * (1 - (Real.exp μ - 1) ^ 2) := by
      rw [Real.exp_neg]
      field_simp [Real.exp_ne_zero μ]
      ring
    rw [hfactor]
    field_simp [Real.exp_ne_zero μ, h1u.ne']
  rw [hratio_eq]
  have hlog_le : Real.log (1 / (1 - (Real.exp μ - 1) ^ 2)) ≤ 16 * μ ^ 2 := by
    have hpos : 0 < 1 / (1 - (Real.exp μ - 1) ^ 2) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpos
    have hsub : 1 / (1 - (Real.exp μ - 1) ^ 2) - 1 =
        (Real.exp μ - 1) ^ 2 / (1 - (Real.exp μ - 1) ^ 2) := by
      field_simp [h1u.ne']
      ring
    have hfrac : (Real.exp μ - 1) ^ 2 / (1 - (Real.exp μ - 1) ^ 2) ≤
        2 * (Real.exp μ - 1) ^ 2 := by
      apply div_le_iff₀ h1u |>.mpr
      nlinarith [sq_nonneg (Real.exp μ - 1), hu]
    have hfin : 2 * (Real.exp μ - 1) ^ 2 ≤ 16 * μ ^ 2 := by nlinarith [hu]
    linarith
  calc
    1 / (1 - (Real.exp μ - 1) ^ 2)
        = Real.exp (Real.log (1 / (1 - (Real.exp μ - 1) ^ 2))) :=
          (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (16 * μ ^ 2) := Real.exp_le_exp.mpr hlog_le

private lemma dbG_hasSum (h : ℕ) (hh : 1 ≤ h) (μ : ℝ) (hμ : |μ| ≤ 1 / 4) :
    HasSum (fun n : ℕ => dbG h n * Real.exp (μ * ((n : ℝ) - h)))
      ((Real.exp (-μ) / (2 - Real.exp μ)) ^ h) := by
  let r : ℝ := Real.exp μ / 2
  have hμ_le : μ ≤ 1 / 4 := (abs_le.mp hμ).2
  have hexp_le : Real.exp μ ≤ Real.exp (1 / 4) := Real.exp_le_exp.mpr hμ_le
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 1 := by
    have h : r ≤ Real.exp (1 / 4) / 2 := by dsimp [r]; linarith
    linarith [dbExp_quarter_lt_two]
  have hr_norm : ‖r‖ < 1 := by
    simpa [Real.norm_eq_abs, abs_of_pos hr_pos] using hr_lt
  have hmc_nat (n : ℕ) :
      Nat.multichoose h n = (n + (h - 1)).choose (h - 1) := by
    rw [Nat.multichoose_eq]
    have hsum : h + n - 1 = n + (h - 1) := by omega
    rw [hsum]
    have hsym := Nat.choose_symm (n := n + (h - 1)) (k := h - 1) (by omega)
    have hsub : n + (h - 1) - (h - 1) = n := by omega
    simpa [hsub] using hsym
  have hmc (n : ℕ) :
      (Nat.multichoose h n : ℝ) = ((n + (h - 1)).choose (h - 1) : ℝ) := by
    exact_mod_cast hmc_nat n
  let A : ℝ := (1 / 2 : ℝ) ^ h * Real.exp (-(μ * h))
  have hbase := hasSum_choose_mul_geometric_of_norm_lt_one (h - 1) (r := r) hr_norm
  have hhas : HasSum (fun n : ℕ => A * (((n + (h - 1)).choose (h - 1) : ℝ) * r ^ n))
      (A * (1 / (1 - r) ^ (h - 1 + 1))) :=
    hbase.mul_left A
  have hsum_eq : A * (1 / (1 - r) ^ (h - 1 + 1)) =
      (Real.exp (-μ) / (2 - Real.exp μ)) ^ h := by
    have hh1 : h - 1 + 1 = h := Nat.sub_add_cancel hh
    rw [hh1]
    have hden_pos : 0 < 2 - Real.exp μ := by
      have h2 : Real.exp μ < 2 := by linarith [dbExp_quarter_lt_two]
      linarith
    have h1r : 1 - r = (2 - Real.exp μ) / 2 := by dsimp [r]; ring
    have hexpneg : (Real.exp (-μ)) ^ h = Real.exp (-(μ * h)) := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    dsimp [A]
    rw [h1r]
    have hdiv : (1 : ℝ) / ((2 - Real.exp μ) / 2) ^ h =
        (2 : ℝ) ^ h / (2 - Real.exp μ) ^ h := by
      rw [div_pow]
      field_simp [hden_pos.ne', pow_ne_zero h (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hdiv]
    conv_rhs => rw [div_pow, hexpneg]
    have htwo : (1 / 2 : ℝ) ^ h * (2 : ℝ) ^ h = 1 := by
      rw [← mul_pow]
      norm_num
    field_simp [hden_pos.ne', pow_ne_zero h hden_pos.ne']
    rw [show (1 / 2 : ℝ) ^ h * (2 : ℝ) ^ h = 1 from htwo]
  have hpoint : (fun n : ℕ => A * (((n + (h - 1)).choose (h - 1) : ℝ) * r ^ n)) =
      (fun n : ℕ => dbG h n * Real.exp (μ * ((n : ℝ) - h))) := by
    funext n
    have hmcn := hmc n
    have hexp : Real.exp (μ * ((n : ℝ) - h)) =
        (Real.exp μ) ^ n * Real.exp (-(μ * h)) := by
      have hadd : μ * ((n : ℝ) - h) = μ * (n : ℝ) + (-(μ * h)) := by ring
      rw [hadd, Real.exp_add]
      congr 1
      rw [mul_comm μ (n : ℝ), Real.exp_nat_mul]
    unfold dbG
    rw [hexp]
    dsimp [A, r]
    rw [hmcn]
    have hpow1 : (2 : ℝ) ^ (n + h) = (2 : ℝ) ^ n * (2 : ℝ) ^ h := pow_add _ _ _
    have hpow2 : (Real.exp μ / 2) ^ n = (Real.exp μ) ^ n / (2 : ℝ) ^ n :=
      div_pow (Real.exp μ) 2 n
    have hpow3 : (1 / 2 : ℝ) ^ h = 1 / (2 : ℝ) ^ h := by rw [one_div, inv_pow, one_div]
    rw [hpow1, hpow2, hpow3]
    have hp2ne : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hphne : (2 : ℝ) ^ h ≠ 0 := pow_ne_zero h (by norm_num)
    field_simp [hp2ne, hphne]
  rw [hpoint, hsum_eq] at hhas
  exact hhas

private lemma dbSum_range_dbG_exp_le (h k : ℕ) (hh : 1 ≤ h) (μ : ℝ)
    (hμ : |μ| ≤ 1 / 4) :
    (∑ n ∈ Finset.range (k + 1), dbG h n * Real.exp (μ * ((n : ℝ) - h))) ≤
      Real.exp (16 * h * μ ^ 2) := by
  have hhas := dbG_hasSum h hh μ hμ
  have hsum_le : (∑ n ∈ Finset.range (k + 1),
      dbG h n * Real.exp (μ * ((n : ℝ) - h))) ≤
      ∑' n : ℕ, dbG h n * Real.exp (μ * ((n : ℝ) - h)) := by
    apply hhas.summable.sum_le_tsum
    intro n hn
    exact mul_nonneg (dbG_nonneg h n) (Real.exp_pos _).le
  have hRpos : 0 < Real.exp (-μ) / (2 - Real.exp μ) := by
    have hden_pos : 0 < 2 - Real.exp μ := by
      have h2 : Real.exp μ < 2 := by
        have := Real.exp_le_exp.mpr ((abs_le.mp hμ).2 : μ ≤ 1 / 4)
        linarith [dbExp_quarter_lt_two]
      linarith
    positivity
  have hpow_le : (Real.exp (-μ) / (2 - Real.exp μ)) ^ h ≤
      (Real.exp (16 * μ ^ 2)) ^ h :=
    pow_le_pow_left₀ hRpos.le (dbExpRatio_le μ hμ) h
  have hexp_eq : (Real.exp (16 * μ ^ 2)) ^ h = Real.exp (16 * h * μ ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  calc
    (∑ n ∈ Finset.range (k + 1), dbG h n * Real.exp (μ * ((n : ℝ) - h)))
        ≤ ∑' n : ℕ, dbG h n * Real.exp (μ * ((n : ℝ) - h)) := hsum_le
    _ = (Real.exp (-μ) / (2 - Real.exp μ)) ^ h := hhas.tsum_eq
    _ ≤ (Real.exp (16 * μ ^ 2)) ^ h := hpow_le
    _ = Real.exp (16 * h * μ ^ 2) := hexp_eq

private lemma dbPow_le_exp_sum (p : ℕ) {x μ : ℝ} (hμ : 0 < μ) :
    x ^ (2 * p) ≤ ((2 * p).factorial : ℝ) * (μ ^ (2 * p))⁻¹ *
      (Real.exp (μ * x) + Real.exp (-(μ * x))) := by
  have ht_nonneg : 0 ≤ |μ * x| := abs_nonneg _
  have h1 : (|μ * x| ^ (2 * p)) / ((2 * p).factorial : ℝ) ≤ Real.exp |μ * x| :=
    Real.pow_div_factorial_le_exp (|μ * x|) ht_nonneg (2 * p)
  have habs_pow : |μ * x| ^ (2 * p) = (μ * x) ^ (2 * p) := by
    rw [pow_mul, sq_abs, ← pow_mul]
  have hexp_abs : Real.exp |μ * x| ≤ Real.exp (μ * x) + Real.exp (-(μ * x)) := by
    rcases le_total 0 (μ * x) with hpos | hneg
    · have h_abs : |μ * x| = μ * x := abs_of_nonneg hpos
      rw [h_abs]
      have := Real.exp_pos (-(μ * x))
      linarith
    · have h_abs : |μ * x| = -(μ * x) := abs_of_nonpos hneg
      rw [h_abs]
      have := Real.exp_pos (μ * x)
      linarith
  have h2 : (μ * x) ^ (2 * p) / ((2 * p).factorial : ℝ) ≤
      Real.exp (μ * x) + Real.exp (-(μ * x)) := by
    rw [← habs_pow]
    linarith
  have hfact_pos : (0 : ℝ) < ((2 * p).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h3 : (μ * x) ^ (2 * p) ≤
      ((2 * p).factorial : ℝ) * (Real.exp (μ * x) + Real.exp (-(μ * x))) := by
    have := (div_le_iff₀ hfact_pos).mp h2
    simpa [mul_comm] using this
  have hμpow_pos : 0 < μ ^ (2 * p) := pow_pos hμ _
  have h4 : x ^ (2 * p) = (μ * x) ^ (2 * p) * (μ ^ (2 * p))⁻¹ := by
    rw [mul_pow]
    field_simp [hμpow_pos.ne']
  calc
    x ^ (2 * p) = (μ * x) ^ (2 * p) * (μ ^ (2 * p))⁻¹ := h4
    _ ≤ (((2 * p).factorial : ℝ) *
          (Real.exp (μ * x) + Real.exp (-(μ * x)))) * (μ ^ (2 * p))⁻¹ := by
        apply mul_le_mul_of_nonneg_right h3
        exact inv_nonneg.mpr hμpow_pos.le
    _ = ((2 * p).factorial : ℝ) * (μ ^ (2 * p))⁻¹ *
          (Real.exp (μ * x) + Real.exp (-(μ * x))) := by ring

private lemma dbSum_dbG_pow_le (p : ℕ) (h k : ℕ) (hh : 1 ≤ h) :
    (∑ n ∈ Finset.range (k + 1), dbG h n * ((n : ℝ) - h) ^ (2 * p)) ≤
      (((2 * p).factorial : ℝ) * (16 : ℝ) ^ p) * (2 * Real.exp 1) * (h : ℝ) ^ p := by
  let lam : ℝ := 1 / (4 * Real.sqrt (h : ℝ))
  have hsqrt_pos : 0 < Real.sqrt (h : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (show 0 < h by omega)
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hsqrt_ge1 : 1 ≤ Real.sqrt (h : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hh)
  have hlam_le : lam ≤ 1 / 4 := by
    dsimp [lam]
    have hden : (4 : ℝ) ≤ 4 * Real.sqrt (h : ℝ) := by nlinarith
    exact one_div_le_one_div_of_le (by norm_num) hden
  have hμpos : |lam| ≤ 1 / 4 := by
    rw [abs_of_pos hlam_pos]
    exact hlam_le
  have hμneg : |-lam| ≤ 1 / 4 := by
    rw [abs_neg, abs_of_pos hlam_pos]
    exact hlam_le
  have hstep : (∑ n ∈ Finset.range (k + 1), dbG h n * ((n : ℝ) - h) ^ (2 * p)) ≤
      ∑ n ∈ Finset.range (k + 1), dbG h n *
        (((2 * p).factorial : ℝ) * (lam ^ (2 * p))⁻¹ *
          (Real.exp (lam * ((n : ℝ) - h)) + Real.exp (-(lam * ((n : ℝ) - h))))) := by
    apply Finset.sum_le_sum
    intro n hn
    apply mul_le_mul_of_nonneg_left (dbPow_le_exp_sum p hlam_pos) (dbG_nonneg h n)
  have hrewrite :
      (∑ n ∈ Finset.range (k + 1), dbG h n *
        (((2 * p).factorial : ℝ) * (lam ^ (2 * p))⁻¹ *
          (Real.exp (lam * ((n : ℝ) - h)) + Real.exp (-(lam * ((n : ℝ) - h)))))) =
      (((2 * p).factorial : ℝ) * (lam ^ (2 * p))⁻¹) *
        ((∑ n ∈ Finset.range (k + 1), dbG h n * Real.exp (lam * ((n : ℝ) - h))) +
          (∑ n ∈ Finset.range (k + 1),
            dbG h n * Real.exp (-(lam * ((n : ℝ) - h))))) := by
    let C : ℝ := ((2 * p).factorial : ℝ) * (lam ^ (2 * p))⁻¹
    let E1 : ℕ → ℝ := fun n => dbG h n * Real.exp (lam * ((n : ℝ) - h))
    let E2 : ℕ → ℝ := fun n => dbG h n * Real.exp (-(lam * ((n : ℝ) - h)))
    change (∑ n ∈ Finset.range (k + 1), dbG h n *
      (C * (Real.exp (lam * ((n : ℝ) - h)) + Real.exp (-(lam * ((n : ℝ) - h)))))) =
      C * ((∑ n ∈ Finset.range (k + 1), E1 n) + (∑ n ∈ Finset.range (k + 1), E2 n))
    have hsplit : (∑ n ∈ Finset.range (k + 1), dbG h n *
        (C * (Real.exp (lam * ((n : ℝ) - h)) + Real.exp (-(lam * ((n : ℝ) - h)))))) =
        (∑ n ∈ Finset.range (k + 1), C * E1 n) +
          (∑ n ∈ Finset.range (k + 1), C * E2 n) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro n hn
      dsimp [E1, E2]
      ring
    rw [hsplit, ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
  have hsum1 := dbSum_range_dbG_exp_le h k hh lam hμpos
  have hsum2 : (∑ n ∈ Finset.range (k + 1),
        dbG h n * Real.exp (-(lam * ((n : ℝ) - h)))) ≤ Real.exp 1 := by
    have hbound := dbSum_range_dbG_exp_le h k hh (-lam) hμneg
    have hrew : (∑ n ∈ Finset.range (k + 1),
        dbG h n * Real.exp (((-lam) * ((n : ℝ) - h)))) =
        ∑ n ∈ Finset.range (k + 1),
          dbG h n * Real.exp (-(lam * ((n : ℝ) - h))) := by
      apply Finset.sum_congr rfl
      intro n hn
      congr 2
      ring
    have hexp : 16 * (h : ℝ) * (-lam) ^ 2 = 1 := by
      have hsqrt_sq : (Real.sqrt (h : ℝ)) ^ 2 = (h : ℝ) := Real.sq_sqrt (by positivity)
      dsimp [lam]
      field_simp [hsqrt_pos.ne']
      nlinarith [hsqrt_sq]
    rw [hrew, hexp] at hbound
    exact hbound
  have hexp1 : 16 * (h : ℝ) * lam ^ 2 = 1 := by
    have hsqrt_sq : (Real.sqrt (h : ℝ)) ^ 2 = (h : ℝ) := Real.sq_sqrt (by positivity)
    dsimp [lam]
    field_simp [hsqrt_pos.ne']
    nlinarith [hsqrt_sq]
  rw [hexp1] at hsum1
  have hlampow : (lam ^ (2 * p))⁻¹ = (16 : ℝ) ^ p * (h : ℝ) ^ p := by
    have hsqrt_sq : (Real.sqrt (h : ℝ)) ^ 2 = (h : ℝ) := Real.sq_sqrt (by positivity)
    have hsqrt_pow : (Real.sqrt (h : ℝ)) ^ (2 * p) = (h : ℝ) ^ p := by
      rw [pow_mul, hsqrt_sq]
    have h4pow : (4 : ℝ) ^ (2 * p) = 16 ^ p := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, pow_mul]
    dsimp [lam]
    rw [one_div, inv_pow, inv_inv, mul_pow, hsqrt_pow, h4pow]
  calc
    (∑ n ∈ Finset.range (k + 1), dbG h n * ((n : ℝ) - h) ^ (2 * p))
        ≤ ∑ n ∈ Finset.range (k + 1), dbG h n *
          (((2 * p).factorial : ℝ) * (lam ^ (2 * p))⁻¹ *
            (Real.exp (lam * ((n : ℝ) - h)) +
              Real.exp (-(lam * ((n : ℝ) - h))))) := hstep
    _ = (((2 * p).factorial : ℝ) * (lam ^ (2 * p))⁻¹) *
          ((∑ n ∈ Finset.range (k + 1), dbG h n * Real.exp (lam * ((n : ℝ) - h))) +
            (∑ n ∈ Finset.range (k + 1),
              dbG h n * Real.exp (-(lam * ((n : ℝ) - h))))) := hrewrite
    _ ≤ (((2 * p).factorial : ℝ) * (lam ^ (2 * p))⁻¹) *
          (Real.exp 1 + Real.exp 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [hsum1, hsum2]
    _ = (((2 * p).factorial : ℝ) * (16 : ℝ) ^ p) * (2 * Real.exp 1) * (h : ℝ) ^ p := by
        rw [hlampow]
        ring



private lemma dbBlockSetSum_add_compl {k : ℕ} (B : Finset (Fin k)) (c : Comp k k) :
    dbBlockSetSum B c + dbBlockSetSum (Finset.univ \ B) c = k := by
  have hdisj : Disjoint B (Finset.univ \ B) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (Finset.mem_sdiff.mp hx').2 hx
  have hunion : B ∪ (Finset.univ \ B) = Finset.univ := by
    ext x
    simp
  rw [dbBlockSetSum, dbBlockSetSum, ← Finset.sum_union hdisj, hunion]
  exact c.2

private lemma dbBlockSetSum_le {k : ℕ} (B : Finset (Fin k)) (c : Comp k k) :
    dbBlockSetSum B c ≤ k := by
  have h := dbBlockSetSum_add_compl B c
  omega

private lemma dbBlockSetSum_compl {k : ℕ} (B : Finset (Fin k)) (c : Comp k k) :
    dbBlockSetSum (Finset.univ \ B) c = k - dbBlockSetSum B c := by
  have h := dbBlockSetSum_add_compl B c
  omega

private lemma dbBlockMoment_eq_dist {k h p : ℕ} (B : Finset (Fin k)) (hB : B.card = h) :
    (∑ c : Comp k k, ((dbBlockSetSum B c : ℝ) - (h : ℝ)) ^ (2 * p)) =
      ∑ n ∈ Finset.range (k + 1),
        ((Nat.multichoose h n * Nat.multichoose (k - h) (k - n) : ℕ) : ℝ) *
          ((n : ℝ) - (h : ℝ)) ^ (2 * p) :=
  dbSum_comp_by_blockSum B hB (fun n => ((n : ℝ) - (h : ℝ)) ^ (2 * p))

private lemma dbBlockMoment_compl {k h p : ℕ} (B : Finset (Fin k)) (hB : B.card = h) :
    (∑ c : Comp k k, ((dbBlockSetSum B c : ℝ) - (h : ℝ)) ^ (2 * p)) =
      ∑ c : Comp k k,
        ((dbBlockSetSum (Finset.univ \ B) c : ℝ) - ((k - h : ℕ) : ℝ)) ^ (2 * p) := by
  have hle : h ≤ k := by
    rw [← hB]
    simpa using Finset.card_le_univ B
  apply Finset.sum_congr rfl
  intro c hc
  have hSle := dbBlockSetSum_le B c
  have hBc := dbBlockSetSum_compl B c
  have hcast : ((dbBlockSetSum (Finset.univ \ B) c : ℝ) - ((k - h : ℕ) : ℝ)) =
      -((dbBlockSetSum B c : ℝ) - (h : ℝ)) := by
    rw [hBc, Nat.cast_sub hSle, Nat.cast_sub hle]
    ring
  rw [hcast]
  have heven : Even (2 * p) := ⟨p, by omega⟩
  exact (heven.neg_pow ((dbBlockSetSum B c : ℝ) - (h : ℝ))).symm

private lemma dbG_mul_eq (h k n : ℕ) (hk : h ≤ k) (hn : n ≤ k) :
    ((Nat.multichoose h n * Nat.multichoose (k - h) (k - n) : ℕ) : ℝ) =
      (2 : ℝ) ^ (2 * k) * (dbG h n * dbG (k - h) (k - n)) := by
  unfold dbG
  push_cast
  have hexp : n + h + ((k - n) + (k - h)) = 2 * k := by omega
  rw [show (2 * k : ℕ) = n + h + ((k - n) + (k - h)) by omega,
    pow_add, pow_add]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma dbCard_comp_eq (k : ℕ) :
    (Fintype.card (Comp k k) : ℝ) = (2 : ℝ) ^ (2 * k) * dbG k k := by
  rw [dbCard_comp]
  unfold dbG
  have hkk : k + k = 2 * k := by omega
  rw [hkk]
  field_simp [pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)]

private lemma dbG_compl_le (h k n : ℕ) (hh : 1 ≤ h) (hhalf : 2 * h ≤ k) (_hn : n ≤ k) :
    dbG (k - h) (k - n) ≤ 16 * dbG k k := by
  have hk1 : 1 ≤ k := by omega
  have hkh1 : 1 ≤ k - h := by omega
  have hk_pos : 0 < Real.sqrt (k : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (show 0 < k by omega)
  have hkh_pos : 0 < Real.sqrt ((k - h : ℕ) : ℝ) := by
    apply Real.sqrt_pos.mpr
    exact_mod_cast (show 0 < k - h by omega)
  have hupper := dbG_le (k - h) (k - n) hkh1
  have hlower := dbG_diag_ge k hk1
  have hk_le : (k : ℝ) ≤ 4 * ((k - h : ℕ) : ℝ) := by
    have : k ≤ 4 * (k - h) := by omega
    exact_mod_cast this
  have hsqrt_le : Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k - h : ℕ) : ℝ) := by
    calc
      Real.sqrt (k : ℝ) ≤ Real.sqrt (4 * ((k - h : ℕ) : ℝ)) := Real.sqrt_le_sqrt hk_le
      _ = 2 * Real.sqrt ((k - h : ℕ) : ℝ) := by
          rw [show (4 : ℝ) * ((k - h : ℕ) : ℝ) = (2 : ℝ) ^ 2 * ((k - h : ℕ) : ℝ)
            by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hratio : 2 / Real.sqrt ((k - h : ℕ) : ℝ) ≤ 4 / Real.sqrt (k : ℝ) := by
    rw [div_le_div_iff₀ hkh_pos hk_pos]
    nlinarith [hsqrt_le]
  have h4 : 4 / Real.sqrt (k : ℝ) ≤ 16 * dbG k k := by
    have heq : 4 / Real.sqrt (k : ℝ) = 16 * (1 / (4 * Real.sqrt (k : ℝ))) := by
      field_simp [hk_pos.ne']
      ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hlower (by norm_num)
  exact (hupper.trans hratio).trans h4


/-- The moment of order `2 p` of the increment of a uniform label bridge of length `k` over `h` steps is
at most a constant times `min(h, k - h) ^ p`. -/
theorem exists_sum_labelBridge_increment_pow_le (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k : ℕ} {i j : Fin (k + 1)}, i ≤ j →
      ∑ b : LabelBridge k, ((b.value j : ℝ) - b.value i) ^ (2 * p) ≤
        Fintype.card (LabelBridge k) * (C * min ((j : ℝ) - i) (k - ((j : ℝ) - i)) ^ p) := by
  let C0 : ℝ := ((2 * p).factorial : ℝ) * (16 : ℝ) ^ p
  let CS : ℝ := C0 * (2 * Real.exp 1)
  let C : ℝ := max 1 (16 * CS)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro k i j hij
  let h : ℕ := j.1 - i.1
  let B : Finset (Fin k) := dbIntervalBlock i j hij
  have hB : B.card = h := dbCard_intervalBlock i j hij
  have hle_hk : h ≤ k := by
    have hj : j.1 ≤ k := Nat.lt_succ_iff.mp j.2
    dsimp [h]
    omega
  have hcast_h : (h : ℝ) = (j : ℝ) - i := by
    dsimp [h]
    rw [Nat.cast_sub hij]
  let hp' : ℕ := min h (k - h)
  have hmin : min ((j : ℝ) - i) (k - ((j : ℝ) - i)) = (hp' : ℝ) := by
    rw [← hcast_h]
    dsimp [hp']
    rw [Nat.cast_min, Nat.cast_sub hle_hk]
  have hterm : ∀ b : LabelBridge k,
      (b.value j : ℝ) - b.value i =
        (dbBlockSetSum B (dbBridgeCompEquiv k b) : ℝ) - (h : ℝ) := by
    intro b
    simpa [h, B] using dbIncrement_eq_blockSetSum_real b hij
  have hLHS : (∑ b : LabelBridge k, ((b.value j : ℝ) - b.value i) ^ (2 * p)) =
      ∑ c : Comp k k, ((dbBlockSetSum B c : ℝ) - (h : ℝ)) ^ (2 * p) := by
    simp_rw [hterm]
    rw [Equiv.sum_comp (dbBridgeCompEquiv k)
      (fun c : Comp k k => ((dbBlockSetSum B c : ℝ) - (h : ℝ)) ^ (2 * p))]
  rw [hLHS, hmin]
  by_cases hp0 : p = 0
  · subst p
    have hsum1 : (∑ c : Comp k k, ((dbBlockSetSum B c : ℝ) - (h : ℝ)) ^ (2 * 0)) =
        (Fintype.card (Comp k k) : ℝ) := by
      simp
    rw [hsum1, ← dbCard_labelBridge_eq_comp k]
    have hC1 : 1 ≤ C := le_max_left _ _
    have hcard_nonneg : 0 ≤ (Fintype.card (LabelBridge k) : ℝ) := by positivity
    calc
      (Fintype.card (LabelBridge k) : ℝ)
          = (Fintype.card (LabelBridge k) : ℝ) * 1 := by ring
      _ ≤ (Fintype.card (LabelBridge k) : ℝ) * C :=
            mul_le_mul_of_nonneg_left hC1 hcard_nonneg
      _ = (Fintype.card (LabelBridge k) : ℝ) *
            (C * min ((j : ℝ) - i) (k - ((j : ℝ) - i)) ^ 0) := by
            rw [pow_zero, mul_one]
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
    by_cases hzero : h = 0 ∨ h = k
    · have hL0 : (∑ c : Comp k k, ((dbBlockSetSum B c : ℝ) - (h : ℝ)) ^ (2 * p)) = 0 := by
        rcases hzero with hh0 | hhk
        · have hB0 : B = ∅ := by
            apply Finset.card_eq_zero.mp
            rw [hB, hh0]
          apply Finset.sum_eq_zero
          intro c hc
          have hz : (dbBlockSetSum B c : ℝ) - (h : ℝ) = 0 := by
            rw [hB0, hh0]
            simp [dbBlockSetSum]
          rw [hz]
          exact zero_pow (by omega)
        · have hBuniv : B = Finset.univ := by
            apply Finset.eq_univ_of_card
            rw [hB, hhk]
            simp
          apply Finset.sum_eq_zero
          intro c hc
          have hsumB : dbBlockSetSum B c = k := by
            rw [hBuniv, dbBlockSetSum]
            exact c.2
          rw [hsumB, hhk]
          have hz : (k : ℝ) - (k : ℝ) = 0 := by ring
          rw [hz]
          exact zero_pow (by omega)
      rw [hL0]
      have hcard0 : 0 ≤ (Fintype.card (LabelBridge k) : ℝ) := by positivity
      have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      exact mul_nonneg hcard0
        (mul_nonneg hCpos.le (pow_nonneg (Nat.cast_nonneg hp') p))
    · have hh_pos : 1 ≤ h := by
        by_contra hlt
        exact hzero (Or.inl (by omega))
      have hk_gt : h < k := by
        by_contra hnot
        exact hzero (Or.inr (by omega))
      have hh' : 1 ≤ hp' := by
        dsimp [hp']
        rcases le_total h (k - h) with hle | hge
        · rw [min_eq_left hle]; exact hh_pos
        · rw [min_eq_right hge]; omega
      have hhalf : 2 * hp' ≤ k := by
        dsimp [hp']
        rcases le_total h (k - h) with hle | hge
        · rw [min_eq_left hle]; omega
        · rw [min_eq_right hge]; omega
      have hhk' : hp' ≤ k := le_trans (min_le_left _ _) (le_of_lt hk_gt)
      let B' : Finset (Fin k) := if h ≤ k - h then B else Finset.univ \ B
      have hB' : B'.card = hp' := by
        dsimp [B', hp']
        by_cases hle : h ≤ k - h
        · simp [hle, hB]
        · have hge : k - h ≤ h := le_of_not_ge hle
          have hcard_compl : (Finset.univ \ B).card = k - h := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ,
              Fintype.card_fin, hB]
          simp [hle, min_eq_right hge, hcard_compl]
      have hmoment :
          (∑ c : Comp k k, ((dbBlockSetSum B c : ℝ) - (h : ℝ)) ^ (2 * p)) =
            ∑ c : Comp k k, ((dbBlockSetSum B' c : ℝ) - (hp' : ℝ)) ^ (2 * p) := by
        dsimp [B', hp']
        by_cases hle : h ≤ k - h
        · simp [hle]
        · have hge : k - h ≤ h := le_of_not_ge hle
          simp [hle, min_eq_right hge]
          exact dbBlockMoment_compl B hB
      have hpow_nonneg : ∀ x : ℝ, 0 ≤ x ^ (2 * p) := by
        intro x
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg x) p
      have hcard_comp_nonneg : 0 ≤ (Fintype.card (Comp k k) : ℝ) := by positivity
      have hpoint_ineq : ∀ n ∈ Finset.range (k + 1),
          ((Nat.multichoose hp' n * Nat.multichoose (k - hp') (k - n) : ℕ) : ℝ) ≤
            16 * (Fintype.card (Comp k k) : ℝ) * dbG hp' n := by
        intro n hn
        have hnle : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        have hk1 : 1 ≤ k := by omega
        have hmul := dbG_mul_eq hp' k n hhk' hnle
        have hcomp := dbG_compl_le hp' k n hh' hhalf hnle
        have hcard := dbCard_comp_eq k
        calc
          ((Nat.multichoose hp' n * Nat.multichoose (k - hp') (k - n) : ℕ) : ℝ)
              = (2 : ℝ) ^ (2 * k) * (dbG hp' n * dbG (k - hp') (k - n)) := hmul
          _ ≤ (2 : ℝ) ^ (2 * k) * (dbG hp' n * (16 * dbG k k)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact mul_le_mul_of_nonneg_left hcomp (dbG_nonneg hp' n)
          _ = 16 * (Fintype.card (Comp k k) : ℝ) * dbG hp' n := by
                rw [hcard]
                ring
      have hsum_le :
          (∑ n ∈ Finset.range (k + 1),
            ((Nat.multichoose hp' n * Nat.multichoose (k - hp') (k - n) : ℕ) : ℝ) *
              ((n : ℝ) - (hp' : ℝ)) ^ (2 * p)) ≤
          (Fintype.card (Comp k k) : ℝ) * (16 * CS * (hp' : ℝ) ^ p) := by
        calc
          (∑ n ∈ Finset.range (k + 1),
            ((Nat.multichoose hp' n * Nat.multichoose (k - hp') (k - n) : ℕ) : ℝ) *
              ((n : ℝ) - (hp' : ℝ)) ^ (2 * p))
              ≤ ∑ n ∈ Finset.range (k + 1),
                  (16 * (Fintype.card (Comp k k) : ℝ) * dbG hp' n) *
                    ((n : ℝ) - (hp' : ℝ)) ^ (2 * p) := by
                apply Finset.sum_le_sum
                intro n hn
                exact mul_le_mul_of_nonneg_right (hpoint_ineq n hn) (hpow_nonneg _)
          _ = 16 * (Fintype.card (Comp k k) : ℝ) *
                (∑ n ∈ Finset.range (k + 1),
                  dbG hp' n * ((n : ℝ) - (hp' : ℝ)) ^ (2 * p)) := by
                rw [Finset.mul_sum]
                apply Finset.sum_congr rfl
                intro n hn
                ring
          _ ≤ 16 * (Fintype.card (Comp k k) : ℝ) * (CS * (hp' : ℝ) ^ p) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                have hbound := dbSum_dbG_pow_le p hp' k hh'
                simpa [CS, C0, mul_assoc] using hbound
          _ = (Fintype.card (Comp k k) : ℝ) * (16 * CS * (hp' : ℝ) ^ p) := by ring
      calc
        (∑ c : Comp k k, ((dbBlockSetSum B c : ℝ) - (h : ℝ)) ^ (2 * p))
            = ∑ c : Comp k k, ((dbBlockSetSum B' c : ℝ) - (hp' : ℝ)) ^ (2 * p) := hmoment
        _ = ∑ n ∈ Finset.range (k + 1),
            ((Nat.multichoose hp' n * Nat.multichoose (k - hp') (k - n) : ℕ) : ℝ) *
              ((n : ℝ) - (hp' : ℝ)) ^ (2 * p) := dbBlockMoment_eq_dist B' hB'
        _ ≤ (Fintype.card (Comp k k) : ℝ) * (16 * CS * (hp' : ℝ) ^ p) := hsum_le
        _ ≤ (Fintype.card (Comp k k) : ℝ) * (C * (hp' : ℝ) ^ p) := by
              apply mul_le_mul_of_nonneg_left _ hcard_comp_nonneg
              apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg hp') p)
              exact le_max_right _ _
        _ = (Fintype.card (LabelBridge k) : ℝ) * (C * (hp' : ℝ) ^ p) := by
              rw [dbCard_labelBridge_eq_comp k]

end LevyMaps
