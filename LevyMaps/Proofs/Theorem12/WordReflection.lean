module

public import LevyMaps.Proofs.Theorem12.WordCodes
public import LevyMaps.Proofs.Theorem12.TwoPointCosts
public import BGW.Tree.Excursion
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.TakeDrop
public import Mathlib.Data.List.GetD
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Option

/-!
# Reflection of the contour of a word of degrees
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Finset

/-- The words of `n` degrees, continued by zeros, whose walk stays nonnegative before its last step and ends at `-1`. -/
def IsExcursionWord (n : ℕ) (k : ℕ → ℕ) : Prop :=
  (∀ i, n ≤ i → k i = 0) ∧ (∀ j < n, 0 ≤ wordWalk k j) ∧ wordWalk k n = -1


namespace WordReflectionAux

mutual
inductive Cactus : Type where
  | nil : Cactus
  | cons : ℕ → CactusList → Cactus → Cactus

inductive CactusList : Type where
  | nil : CactusList
  | cons : Cactus → CactusList → CactusList
end

namespace CactusList

def clen : CactusList → ℕ
  | CactusList.nil => 0
  | CactusList.cons _ cs => CactusList.clen cs + 1

def toList : CactusList → List Cactus
  | CactusList.nil => []
  | CactusList.cons c cs => c :: CactusList.toList cs

def ofList : List Cactus → CactusList
  | [] => CactusList.nil
  | c :: cs => CactusList.cons c (CactusList.ofList cs)

def append : CactusList → CactusList → CactusList
  | CactusList.nil, b => b
  | CactusList.cons c cs, b => CactusList.cons c (CactusList.append cs b)

end CactusList

mutual
def CactusList.words : CactusList → List ℕ
  | CactusList.nil => []
  | CactusList.cons c cs => Cactus.word c ++ CactusList.words cs

def Cactus.word : Cactus → List ℕ
  | Cactus.nil => [0]
  | Cactus.cons k cs rest => k :: (CactusList.words cs ++ Cactus.word rest)
end

mutual
def CactusList.Valid : CactusList → Prop
  | CactusList.nil => True
  | CactusList.cons c cs => Cactus.Valid c ∧ CactusList.Valid cs

def Cactus.Valid : Cactus → Prop
  | Cactus.nil => True
  | Cactus.cons k cs rest =>
      1 ≤ k ∧ CactusList.clen cs + 1 = k ∧ CactusList.Valid cs ∧ Cactus.Valid rest
end

def Cactus.append : Cactus → Cactus → Cactus
  | Cactus.nil, b => b
  | Cactus.cons k cs rest, b => Cactus.cons k cs (Cactus.append rest b)

mutual
def Cactus.mirror : Cactus → Cactus
  | Cactus.nil => Cactus.nil
  | Cactus.cons k cs rest =>
      Cactus.append (Cactus.mirror rest)
        (Cactus.cons k (CactusList.mirrorAux cs CactusList.nil) Cactus.nil)

def CactusList.mirrorAux : CactusList → CactusList → CactusList
  | CactusList.nil, acc => acc
  | CactusList.cons c cs, acc =>
      CactusList.mirrorAux cs (CactusList.cons (Cactus.mirror c) acc)
end

private theorem Cactus.mutual_induction
    {motiveC : Cactus → Prop} {motiveL : CactusList → Prop}
    (hCnil : motiveC Cactus.nil)
    (hCcons : ∀ (k : ℕ) (cs : CactusList) (rest : Cactus),
      motiveL cs → motiveC rest → motiveC (Cactus.cons k cs rest))
    (hLnil : motiveL CactusList.nil)
    (hLcons : ∀ (c : Cactus) (cs : CactusList),
      motiveC c → motiveL cs → motiveL (CactusList.cons c cs)) :
    (∀ c, motiveC c) ∧ (∀ cs, motiveL cs) := by
  constructor
  · intro c
    exact Cactus.rec (motive_1 := motiveC) (motive_2 := motiveL)
      hCnil hCcons hLnil hLcons c
  · intro cs
    exact CactusList.rec (motive_1 := motiveC) (motive_2 := motiveL)
      hCnil hCcons hLnil hLcons cs

private lemma CactusList.clen_toList (cs : CactusList) :
    cs.toList.length = cs.clen := by
  have h := (Cactus.mutual_induction (motiveC := fun _ => True)
    (motiveL := fun cs => cs.toList.length = cs.clen)
    trivial (fun _ _ _ _ _ => trivial) rfl
    (fun c cs _ ih => by simpa [CactusList.toList, CactusList.clen] using ih)).2 cs
  exact h

private lemma CactusList.ofList_toList (cs : CactusList) :
    CactusList.ofList cs.toList = cs := by
  have h := (Cactus.mutual_induction (motiveC := fun _ => True)
    (motiveL := fun cs => CactusList.ofList cs.toList = cs)
    trivial (fun _ _ _ _ _ => trivial) rfl
    (fun c cs _ ih => by simpa [CactusList.toList, CactusList.ofList] using ih)).2 cs
  exact h

private lemma CactusList.toList_ofList (l : List Cactus) :
    (CactusList.ofList l).toList = l := by
  induction l with
  | nil => rfl
  | cons c cs ih => simp [CactusList.toList, CactusList.ofList, ih]

private lemma CactusList.clen_ofList (l : List Cactus) :
    (CactusList.ofList l).clen = l.length := by
  induction l with
  | nil => rfl
  | cons c cs ih => simp [CactusList.clen, CactusList.ofList, ih]

private lemma CactusList.words_eq_flatten (cs : CactusList) :
    CactusList.words cs = (cs.toList.map Cactus.word).flatten := by
  have h := (Cactus.mutual_induction (motiveC := fun _ => True)
    (motiveL := fun cs => CactusList.words cs = (cs.toList.map Cactus.word).flatten)
    trivial (fun _ _ _ _ _ => trivial) rfl
    (fun c cs _ ih => by
      simp only [CactusList.words, CactusList.toList, List.map_cons, List.flatten_cons]
      rw [ih])).2 cs
  exact h


private lemma wordWalk_zero' (k : ℕ → ℕ) : wordWalk k 0 = 0 := by
  simp [wordWalk]

private lemma wordWalk_succ' (k : ℕ → ℕ) (i : ℕ) :
    wordWalk k (i + 1) = wordWalk k i + ((k i : ℤ) - 1) := by
  rw [wordWalk, wordWalk, Finset.sum_range_succ]

private lemma wordInf_le_of_mem {k : ℕ → ℕ} {a b j : ℕ} (haj : a ≤ j) (hjb : j ≤ b) :
    wordInf k a b ≤ wordWalk k j :=
  Finset.inf'_le (wordWalk k) (Finset.mem_insert.mpr (Or.inr (Finset.mem_Icc.mpr ⟨haj, hjb⟩)))

private lemma sum_range_succ_shift {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), f i = f 0 + ∑ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma sum_range_getD (l : List ℕ) (b : ℕ) :
    ∑ i ∈ Finset.range b, l.getD i 0 = (l.take b).sum := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih =>
      cases b with
      | zero => simp
      | succ b =>
          rw [sum_range_succ_shift, List.take_succ_cons, List.sum_cons]
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          rw [ih b]

private def listWord (l : List ℕ) : ℕ → ℕ := fun i => l.getD i 0

private lemma wordWalk_listWord (l : List ℕ) (b : ℕ) :
    wordWalk (listWord l) b = ((l.take b).sum : ℤ) - (b : ℤ) := by
  rw [wordWalk]
  have h : ∑ i ∈ Finset.range b, (listWord l i : ℤ) = ((l.take b).sum : ℤ) := by
    exact_mod_cast sum_range_getD l b
  rw [← h, Finset.sum_sub_distrib]
  simp

private lemma List.sum_map_sub_one (l : List ℕ) :
    (l.map (fun d : ℕ => (d : ℤ) - 1)).sum = (l.sum : ℤ) - (l.length : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]; ring

private lemma wordWalk_listWord_eq_increments (l : List ℕ) (j : ℕ) (hj : j ≤ l.length) :
    wordWalk (listWord l) j = ((l.map (fun d : ℕ => (d : ℤ) - 1)).take j).sum := by
  rw [wordWalk_listWord, ← List.map_take, List.sum_map_sub_one]
  have hlen : (l.take j).length = j := by
    simp [List.length_take, Nat.min_eq_left hj]
  rw [hlen]

private lemma CactusList.ind {motive : CactusList → Prop}
    (nil : motive CactusList.nil)
    (cons : ∀ c cs, motive cs → motive (CactusList.cons c cs)) :
    ∀ cs, motive cs :=
  fun cs => (Cactus.mutual_induction (motiveC := fun _ => True) (motiveL := motive)
    trivial (fun _ _ _ _ _ => trivial) nil (fun c cs _ ih => cons c cs ih)).2 cs

private lemma CactusList.clen_append (a b : CactusList) :
    (CactusList.append a b).clen = a.clen + b.clen := by
  refine CactusList.ind (motive := fun a => (CactusList.append a b).clen = a.clen + b.clen)
    ?_ ?_ a
  · simp [CactusList.append, CactusList.clen]
  · intro c cs ih
    simp [CactusList.append, CactusList.clen, ih]
    omega

private lemma CactusList.append_nil (a : CactusList) :
    CactusList.append a CactusList.nil = a := by
  refine CactusList.ind (motive := fun a => CactusList.append a CactusList.nil = a)
    rfl ?_ a
  intro c cs ih
  simp [CactusList.append, ih]

private lemma CactusList.append_assoc (a b c : CactusList) :
    CactusList.append (CactusList.append a b) c =
      CactusList.append a (CactusList.append b c) := by
  refine CactusList.ind
    (motive := fun a => CactusList.append (CactusList.append a b) c =
      CactusList.append a (CactusList.append b c)) ?_ ?_ a
  · rfl
  · intro x xs ih
    simp [CactusList.append, ih]

private lemma CactusList.append_cons_nil (c : Cactus) (acc : CactusList) :
    CactusList.append (CactusList.cons c CactusList.nil) acc = CactusList.cons c acc := rfl

private lemma CactusList.clen_mirrorAux (cs : CactusList) :
    ∀ acc, (CactusList.mirrorAux cs acc).clen = cs.clen + acc.clen := by
  refine CactusList.ind
    (motive := fun cs => ∀ acc, (CactusList.mirrorAux cs acc).clen = cs.clen + acc.clen) ?_ ?_ cs
  · intro acc; simp [CactusList.mirrorAux, CactusList.clen]
  · intro c cs ih acc
    simp only [CactusList.mirrorAux, CactusList.clen]
    rw [ih (CactusList.cons (Cactus.mirror c) acc)]
    simp [CactusList.clen]
    omega

private lemma CactusList.mirrorAux_eq_append (cs acc : CactusList) :
    CactusList.mirrorAux cs acc =
      CactusList.append (CactusList.mirrorAux cs CactusList.nil) acc := by
  have h : ∀ cs acc, CactusList.mirrorAux cs acc =
      CactusList.append (CactusList.mirrorAux cs CactusList.nil) acc := by
    intro cs
    refine CactusList.ind
      (motive := fun cs => ∀ acc, CactusList.mirrorAux cs acc =
        CactusList.append (CactusList.mirrorAux cs CactusList.nil) acc) ?_ ?_ cs
    · intro acc; rfl
    · intro c cs ih acc
      rw [CactusList.mirrorAux, ih (CactusList.cons (Cactus.mirror c) acc)]
      rw [CactusList.mirrorAux]
      rw [ih (CactusList.cons (Cactus.mirror c) CactusList.nil)]
      rw [CactusList.append_assoc]
      rfl
  exact h cs acc

private lemma CactusList.mirrorAux_append_nil (a b : CactusList) :
    CactusList.mirrorAux (CactusList.append a b) CactusList.nil =
      CactusList.append (CactusList.mirrorAux b CactusList.nil)
        (CactusList.mirrorAux a CactusList.nil) := by
  refine CactusList.ind
    (motive := fun a => CactusList.mirrorAux (CactusList.append a b) CactusList.nil =
      CactusList.append (CactusList.mirrorAux b CactusList.nil)
        (CactusList.mirrorAux a CactusList.nil)) ?_ ?_ a
  · simp [CactusList.append, CactusList.mirrorAux, CactusList.append_nil]
  · intro c cs ih
    rw [CactusList.append, CactusList.mirrorAux,
      CactusList.mirrorAux_eq_append (CactusList.append cs b) (CactusList.cons (Cactus.mirror c) CactusList.nil)]
    rw [ih]
    rw [CactusList.mirrorAux]
    rw [CactusList.mirrorAux_eq_append cs (CactusList.cons (Cactus.mirror c) CactusList.nil)]
    rw [CactusList.append_assoc]

private lemma Cactus.append_nil (a : Cactus) : Cactus.append a Cactus.nil = a := by
  refine (Cactus.mutual_induction (motiveC := fun a => Cactus.append a Cactus.nil = a)
    (motiveL := fun _ => True) rfl ?_ trivial (fun _ _ _ _ => trivial)).1 a
  intro k cs rest _ ih
  simp [Cactus.append, ih]

private lemma Cactus.append_assoc (a b c : Cactus) :
    Cactus.append (Cactus.append a b) c = Cactus.append a (Cactus.append b c) := by
  refine (Cactus.mutual_induction
    (motiveC := fun a => Cactus.append (Cactus.append a b) c =
      Cactus.append a (Cactus.append b c))
    (motiveL := fun _ => True) rfl ?_ trivial (fun _ _ _ _ => trivial)).1 a
  intro k cs rest _ ih
  simp [Cactus.append, ih]

private lemma Cactus.word_ends_zero (c : Cactus) : ∃ l : List ℕ, Cactus.word c = l ++ [0] := by
  refine (Cactus.mutual_induction (motiveC := fun c => ∃ l, Cactus.word c = l ++ [0])
    (motiveL := fun _ => True) ⟨[], rfl⟩ ?_ trivial (fun _ _ _ _ => trivial)).1 c
  intro k cs rest _ ih
  rcases ih with ⟨l, hl⟩
  refine ⟨k :: (CactusList.words cs ++ l), ?_⟩
  simp [Cactus.word, hl, List.append_assoc]

private lemma dropLast_cons_append_singleton (a : ℕ) (xs : List ℕ) :
    (a :: (xs ++ [0])).dropLast = a :: xs := by
  have h : a :: (xs ++ [0]) = (a :: xs) ++ [0] := by simp
  rw [h, List.dropLast_concat]

private lemma Cactus.word_append (a b : Cactus) :
    Cactus.word (Cactus.append a b) = (Cactus.word a).dropLast ++ Cactus.word b := by
  refine (Cactus.mutual_induction
    (motiveC := fun a => Cactus.word (Cactus.append a b) =
      (Cactus.word a).dropLast ++ Cactus.word b)
    (motiveL := fun _ => True) ?_ ?_ trivial (fun _ _ _ _ => trivial)).1 a
  · simp [Cactus.append, Cactus.word]
  · intro k cs rest _ ih
    rw [Cactus.append, Cactus.word, ih]
    rw [Cactus.word]
    rcases Cactus.word_ends_zero rest with ⟨l, hl⟩
    rw [hl, List.dropLast_concat]
    conv_rhs => rw [← List.append_assoc (CactusList.words cs) l [0]]
    rw [dropLast_cons_append_singleton, List.cons_append, List.append_assoc]

private lemma Cactus.mirror_cons_nil (k : ℕ) (cs : CactusList) :
    Cactus.mirror (Cactus.cons k cs Cactus.nil) =
      Cactus.cons k (CactusList.mirrorAux cs CactusList.nil) Cactus.nil := rfl

private lemma Cactus.mirror_append (a b : Cactus) :
    Cactus.mirror (Cactus.append a b) =
      Cactus.append (Cactus.mirror b) (Cactus.mirror a) := by
  refine (Cactus.mutual_induction
    (motiveC := fun a => Cactus.mirror (Cactus.append a b) =
      Cactus.append (Cactus.mirror b) (Cactus.mirror a))
    (motiveL := fun _ => True) ?_ ?_ trivial (fun _ _ _ _ => trivial)).1 a
  · simp [Cactus.append, Cactus.mirror, Cactus.append_nil]
  · intro k cs rest _ ih
    rw [Cactus.append, Cactus.mirror, ih, Cactus.append_assoc]
    rfl

private lemma Cactus.mirror_mirror (c : Cactus) : Cactus.mirror (Cactus.mirror c) = c := by
  refine (Cactus.mutual_induction
    (motiveC := fun c => Cactus.mirror (Cactus.mirror c) = c)
    (motiveL := fun cs => CactusList.mirrorAux
      (CactusList.mirrorAux cs CactusList.nil) CactusList.nil = cs) ?_ ?_ ?_ ?_).1 c
  · rfl
  · intro k cs rest hcs hrest
    rw [Cactus.mirror, Cactus.mirror_append, Cactus.mirror_cons_nil, hrest, hcs]
    rfl
  · rfl
  · intro c cs hc hcs
    have h1 : CactusList.mirrorAux (CactusList.cons c cs) CactusList.nil =
        CactusList.mirrorAux cs (CactusList.cons (Cactus.mirror c) CactusList.nil) := rfl
    have h2 : CactusList.mirrorAux (CactusList.cons (Cactus.mirror c) CactusList.nil)
        CactusList.nil =
        CactusList.cons (Cactus.mirror (Cactus.mirror c)) CactusList.nil := rfl
    have h3 : CactusList.mirrorAux cs (CactusList.cons (Cactus.mirror c) CactusList.nil) =
        CactusList.append (CactusList.mirrorAux cs CactusList.nil)
          (CactusList.cons (Cactus.mirror c) CactusList.nil) :=
      CactusList.mirrorAux_eq_append cs (CactusList.cons (Cactus.mirror c) CactusList.nil)
    rw [h1, h3, CactusList.mirrorAux_append_nil, h2, hc, hcs]
    rfl

private lemma CactusList.mirrorAux_mirrorAux (cs : CactusList) :
    CactusList.mirrorAux (CactusList.mirrorAux cs CactusList.nil) CactusList.nil = cs := by
  have h := (Cactus.mutual_induction
    (motiveC := fun c => Cactus.mirror (Cactus.mirror c) = c)
    (motiveL := fun cs => CactusList.mirrorAux
      (CactusList.mirrorAux cs CactusList.nil) CactusList.nil = cs) ?_ ?_ ?_ ?_)
  · exact h.2 cs
  · rfl
  · intro k cs rest hcs hrest
    rw [Cactus.mirror, Cactus.mirror_append, Cactus.mirror_cons_nil, hrest, hcs]
    rfl
  · rfl
  · intro c cs hc hcs
    have h1 : CactusList.mirrorAux (CactusList.cons c cs) CactusList.nil =
        CactusList.mirrorAux cs (CactusList.cons (Cactus.mirror c) CactusList.nil) := rfl
    have h2 : CactusList.mirrorAux (CactusList.cons (Cactus.mirror c) CactusList.nil)
        CactusList.nil =
        CactusList.cons (Cactus.mirror (Cactus.mirror c)) CactusList.nil := rfl
    have h3 : CactusList.mirrorAux cs (CactusList.cons (Cactus.mirror c) CactusList.nil) =
        CactusList.append (CactusList.mirrorAux cs CactusList.nil)
          (CactusList.cons (Cactus.mirror c) CactusList.nil) :=
      CactusList.mirrorAux_eq_append cs (CactusList.cons (Cactus.mirror c) CactusList.nil)
    rw [h1, h3, CactusList.mirrorAux_append_nil, h2, hc, hcs]
    rfl

private lemma CactusList.valid_append (a b : CactusList)
    (ha : CactusList.Valid a) (hb : CactusList.Valid b) :
    CactusList.Valid (CactusList.append a b) := by
  refine CactusList.ind
    (motive := fun a => CactusList.Valid a → CactusList.Valid (CactusList.append a b))
    ?_ ?_ a ha
  · intro _; exact hb
  · intro c cs ih h
    rcases h with ⟨hc, hcs⟩
    exact ⟨hc, ih hcs⟩

private lemma Cactus.valid_append (a b : Cactus)
    (ha : Cactus.Valid a) (hb : Cactus.Valid b) :
    Cactus.Valid (Cactus.append a b) := by
  refine (Cactus.mutual_induction
    (motiveC := fun a => Cactus.Valid a → Cactus.Valid (Cactus.append a b))
    (motiveL := fun _ => True) ?_ ?_ trivial (fun _ _ _ _ => trivial)).1 a ha
  · intro _; exact hb
  · intro k cs rest _ ih h
    rcases h with ⟨hk, hlen, hcs, hrest⟩
    exact ⟨hk, hlen, hcs, ih hrest⟩

private lemma Cactus.valid_mirror (c : Cactus) (hc : Cactus.Valid c) :
    Cactus.Valid (Cactus.mirror c) := by
  have h := (Cactus.mutual_induction
    (motiveC := fun c => Cactus.Valid c → Cactus.Valid (Cactus.mirror c))
    (motiveL := fun cs => ∀ acc, CactusList.Valid cs → CactusList.Valid acc →
      CactusList.Valid (CactusList.mirrorAux cs acc)) ?_ ?_ ?_ ?_)
  · exact h.1 c hc
  · intro _; exact trivial
  · intro k cs rest hcs hrest hv
    rcases hv with ⟨hk, hlen, hcsValid, hrestValid⟩
    rw [Cactus.mirror]
    apply Cactus.valid_append
    · exact hrest hrestValid
    · refine ⟨hk, ?_, ?_, trivial⟩
      · calc
          (CactusList.mirrorAux cs CactusList.nil).clen + 1 = cs.clen + 1 := by
            rw [CactusList.clen_mirrorAux]
            simp [CactusList.clen]
          _ = k := hlen
      · exact hcs CactusList.nil hcsValid trivial
  · intro acc _ hacc; exact hacc
  · intro c cs hc hcs acc hv haccValid
    rcases hv with ⟨hcValid, hcsValid⟩
    rw [CactusList.mirrorAux]
    exact hcs (CactusList.cons (Cactus.mirror c) acc) hcsValid
      ⟨hc hcValid, haccValid⟩

private def cactusOfForest : List Cactus → Cactus
  | [] => Cactus.nil
  | c :: cs =>
      Cactus.cons (c :: cs).length (CactusList.ofList (c :: cs).dropLast)
        ((c :: cs).getLast (by simp))

private def cactusOfTree (t : BGW.PlaneTree) : Cactus :=
  BGW.PlaneTree.fold cactusOfForest t

private lemma cactusOfTree_node (ts : List BGW.PlaneTree) :
    cactusOfTree (BGW.PlaneTree.node ts) =
      cactusOfForest (ts.map cactusOfTree) := by
  rw [cactusOfTree, BGW.PlaneTree.fold_node]
  rfl

private lemma CactusList.valid_ofList (l : List Cactus)
    (h : ∀ c ∈ l, Cactus.Valid c) : CactusList.Valid (CactusList.ofList l) := by
  induction l with
  | nil => trivial
  | cons c cs ih =>
      exact ⟨h c (by simp), ih (fun x hx => h x (by simp [hx]))⟩

private lemma cactusOfTree_valid (t : BGW.PlaneTree) : Cactus.Valid (cactusOfTree t) := by
  induction t with
  | node ts ih =>
      rw [cactusOfTree_node]
      cases ts with
      | nil => simp [cactusOfForest, Cactus.Valid]
      | cons t0 ts' =>
          let cs := (t0 :: ts').map cactusOfTree
          have hcs_valid : ∀ c ∈ cs, Cactus.Valid c := by
            intro c hc
            rw [List.mem_map] at hc
            obtain ⟨s, hs, rfl⟩ := hc
            exact ih s hs
          have hcs_ne : cs ≠ [] := by simp [cs]
          have hlen_pos : 1 ≤ cs.length := by
            have := List.length_pos_of_ne_nil hcs_ne
            exact this
          simp only [cactusOfForest, List.map_cons]
          refine ⟨hlen_pos, ?_, ?_, ?_⟩
          · rw [CactusList.clen_ofList]
            have hdrop : (cs.dropLast).length + 1 = cs.length := by
              have h := congrArg List.length (List.dropLast_append_getLast hcs_ne)
              simpa using h
            exact hdrop
          · exact CactusList.valid_ofList (cs.dropLast)
              (fun c hc => hcs_valid c (List.mem_of_mem_dropLast hc))
          · exact hcs_valid _ (List.getLast_mem hcs_ne)

private lemma CactusList.words_ofList (l : List Cactus) :
    CactusList.words (CactusList.ofList l) = (l.map Cactus.word).flatten := by
  rw [CactusList.words_eq_flatten, CactusList.toList_ofList]

private lemma List.map_eq_map_dropLast_append_getLast {α β : Type*} (f : α → β)
    (l : List α) (h : l ≠ []) :
    l.map f = l.dropLast.map f ++ [f (l.getLast h)] := by
  have h0 := List.dropLast_append_getLast h
  calc
    l.map f = (l.dropLast ++ [l.getLast h]).map f := by rw [h0]
    _ = _ := by simp

private lemma List.map_dropLast_eq {α β : Type*} (f : α → β) :
    ∀ l : List α, (l.map f).dropLast = l.dropLast.map f
  | [] => rfl
  | [a] => rfl
  | a :: b :: l => by
      simp

private lemma Cactus.word_cactusOfTree (t : BGW.PlaneTree) :
    Cactus.word (cactusOfTree t) = t.degrees := by
  induction t with
  | node ts ih =>
      rw [cactusOfTree_node]
      cases ts with
      | nil => simp [cactusOfForest, Cactus.word, BGW.PlaneTree.degrees_node]
      | cons t0 ts' =>
          let cs := (t0 :: ts').map cactusOfTree
          have hne : cs ≠ [] := by simp [cs]
          have hmapwords : cs.map Cactus.word = (t0 :: ts').map BGW.PlaneTree.degrees := by
            simp only [cs, List.map_map]
            apply List.map_congr_left
            intro s hs
            exact ih s hs
          have hlast : Cactus.word (cs.getLast hne) = ((t0 :: ts').getLast (by simp)).degrees := by
            simp only [cs, List.getLast_map]
            exact ih _ (List.getLast_mem (by simp))
          have hlen : cs.length = (t0 :: ts').length := by simp [cs]
          simp only [cactusOfForest, List.map_cons]
          rw [Cactus.word, CactusList.words_ofList]
          change cs.length :: ((cs.dropLast).map Cactus.word).flatten ++ Cactus.word (cs.getLast hne) =
            BGW.PlaneTree.degrees (BGW.PlaneTree.node (t0 :: ts'))
          rw [BGW.PlaneTree.degrees_node, hlen]
          have hdropmap : (cs.dropLast).map Cactus.word = ((t0 :: ts').dropLast).map BGW.PlaneTree.degrees := by
            have h := congrArg List.dropLast hmapwords
            rw [List.map_dropLast_eq Cactus.word cs,
              List.map_dropLast_eq BGW.PlaneTree.degrees (t0 :: ts')] at h
            exact h
          rw [hdropmap, hlast]
          have hsplit := List.map_eq_map_dropLast_append_getLast
            BGW.PlaneTree.degrees (t0 :: ts') (by simp)
          rw [hsplit, List.flatten_append]
          simp

mutual
private def Cactus.toTree : Cactus → BGW.PlaneTree
  | Cactus.nil => BGW.PlaneTree.leaf
  | Cactus.cons _ cs rest =>
      BGW.PlaneTree.node (CactusList.toTreeList cs ++ [Cactus.toTree rest])

private def CactusList.toTreeList : CactusList → List BGW.PlaneTree
  | CactusList.nil => []
  | CactusList.cons c cs => Cactus.toTree c :: CactusList.toTreeList cs
end

private lemma CactusList.length_toTreeList (cs : CactusList) :
    (CactusList.toTreeList cs).length = cs.clen := by
  refine CactusList.ind (motive := fun cs => (CactusList.toTreeList cs).length = cs.clen)
    rfl ?_ cs
  intro c cs ih
  simp [CactusList.toTreeList, CactusList.clen, ih]

private lemma List.getLast_concat_eq {α : Type*} (l : List α) (a : α)
    (h : l ++ [a] ≠ []) : (l ++ [a]).getLast h = a := by
  simp

private lemma cactusOfForest_eq_cons (l : List Cactus) (h : l ≠ []) :
    cactusOfForest l = Cactus.cons l.length (CactusList.ofList l.dropLast) (l.getLast h) := by
  cases l with
  | nil => contradiction
  | cons c cs => rfl

private lemma Cactus.cactusOfTree_toTree (c : Cactus) (hc : Cactus.Valid c) :
    cactusOfTree (Cactus.toTree c) = c := by
  have h := (Cactus.mutual_induction
    (motiveC := fun c => Cactus.Valid c → cactusOfTree (Cactus.toTree c) = c)
    (motiveL := fun cs => CactusList.Valid cs →
      (CactusList.toTreeList cs).map cactusOfTree = cs.toList) ?_ ?_ ?_ ?_)
  · exact h.1 c hc
  · intro _
    simp [Cactus.toTree, cactusOfTree, cactusOfForest, BGW.PlaneTree.leaf]
  · intro k cs rest hcs hrest hv
    rcases hv with ⟨hk, hlen, hcsValid, hrestValid⟩
    rw [Cactus.toTree, cactusOfTree_node]
    have hmap : (CactusList.toTreeList cs ++ [Cactus.toTree rest]).map cactusOfTree =
        cs.toList ++ [rest] := by
      rw [List.map_append, hcs hcsValid, List.map_singleton, hrest hrestValid]
    rw [hmap]
    have hne : cs.toList ++ [rest] ≠ [] := by simp
    rw [cactusOfForest_eq_cons _ hne]
    rw [List.dropLast_concat, CactusList.ofList_toList, List.getLast_concat_eq]
    have hlen' : (cs.toList ++ [rest]).length = k := by
      simp [CactusList.clen_toList, hlen]
    rw [hlen']
  · intro _
    simp [CactusList.toTreeList, CactusList.toList]
  · intro c cs hc hcs hv
    rcases hv with ⟨hcValid, hcsValid⟩
    simp [CactusList.toTreeList, CactusList.toList, hc hcValid, hcs hcsValid]

private lemma Cactus.degrees_toTree (c : Cactus) (hc : Cactus.Valid c) :
    (Cactus.toTree c).degrees = Cactus.word c := by
  have h := (Cactus.mutual_induction
    (motiveC := fun c => Cactus.Valid c → (Cactus.toTree c).degrees = Cactus.word c)
    (motiveL := fun cs => CactusList.Valid cs →
      ((CactusList.toTreeList cs).map BGW.PlaneTree.degrees).flatten =
        CactusList.words cs) ?_ ?_ ?_ ?_)
  · exact h.1 c hc
  · intro _
    simp [Cactus.toTree, Cactus.word, BGW.PlaneTree.leaf, BGW.PlaneTree.degrees_node]
  · intro k cs rest hcs hrest hv
    rcases hv with ⟨hk, hlen, hcsValid, hrestValid⟩
    rw [Cactus.toTree, BGW.PlaneTree.degrees_node]
    have hlen' : (CactusList.toTreeList cs ++ [Cactus.toTree rest]).length = k := by
      simp [CactusList.length_toTreeList, hlen]
    rw [hlen']
    have hflat : ((CactusList.toTreeList cs ++ [Cactus.toTree rest]).map
          BGW.PlaneTree.degrees).flatten =
        ((CactusList.toTreeList cs).map BGW.PlaneTree.degrees).flatten ++
          (Cactus.toTree rest).degrees := by
      simp
    rw [hflat, hcs hcsValid, hrest hrestValid]
    rfl
  · intro _
    simp [CactusList.toTreeList, CactusList.words]
  · intro c cs hc hcs hv
    rcases hv with ⟨hcValid, hcsValid⟩
    simp [CactusList.toTreeList, hc hcValid, hcs hcsValid, CactusList.words]

private lemma Cactus.word_ne_nil (c : Cactus) : Cactus.word c ≠ [] := by
  rcases Cactus.word_ends_zero c with ⟨l, hl⟩
  rw [hl]
  simp

private def IsExcList (l : List ℕ) : Prop :=
  l ≠ [] ∧ (l.sum : ℤ) + 1 = (l.length : ℤ) ∧
    ∀ i < l.length, 0 ≤ wordWalk (listWord l) i

private lemma IsExcList.length_pos {l : List ℕ} (hl : IsExcList l) : 0 < l.length :=
  List.length_pos_of_ne_nil hl.1

private lemma IsExcList.walk_length {l : List ℕ} (hl : IsExcList l) :
    wordWalk (listWord l) l.length = -1 := by
  obtain ⟨_, hsum, _⟩ := hl
  rw [wordWalk_listWord, List.take_length]
  omega

private lemma IsExcList.walk_last_minus_one {l : List ℕ} (hl : IsExcList l) :
    wordWalk (listWord l) (l.length - 1) = 0 := by
  have hlast := IsExcList.walk_length hl
  obtain ⟨hne, _, hpref⟩ := hl
  have hm : 0 < l.length := List.length_pos_of_ne_nil hne
  have hlt : l.length - 1 < l.length := by omega
  have hge := hpref (l.length - 1) hlt
  have hstep : wordWalk (listWord l) l.length =
      wordWalk (listWord l) (l.length - 1) + ((listWord l (l.length - 1) : ℤ) - 1) := by
    conv_lhs => rw [show l.length = (l.length - 1) + 1 by omega]
    rw [wordWalk_succ']
  have hd_nonneg : (0 : ℤ) ≤ (listWord l (l.length - 1) : ℤ) := by
    exact_mod_cast Nat.zero_le (listWord l (l.length - 1))
  have hd_le : (listWord l (l.length - 1) : ℤ) ≤ 0 := by omega
  omega

private lemma IsExcList.last_degree_zero {l : List ℕ} (hl : IsExcList l) :
    l.getD (l.length - 1) 0 = 0 := by
  have hlast := IsExcList.walk_length hl
  obtain ⟨hne, _, hpref⟩ := hl
  have hm : 0 < l.length := List.length_pos_of_ne_nil hne
  have hlt : l.length - 1 < l.length := by omega
  have hge := hpref (l.length - 1) hlt
  have hstep : wordWalk (listWord l) l.length =
      wordWalk (listWord l) (l.length - 1) + ((l.getD (l.length - 1) 0 : ℤ) - 1) := by
    conv_lhs => rw [show l.length = (l.length - 1) + 1 by omega]
    rw [wordWalk_succ']
    rfl
  have hd_nonneg : (0 : ℤ) ≤ (l.getD (l.length - 1) 0 : ℤ) := by
    exact_mod_cast Nat.zero_le (l.getD (l.length - 1) 0)
  have hd_le : (l.getD (l.length - 1) 0 : ℤ) ≤ 0 := by omega
  have hd_le' : l.getD (l.length - 1) 0 ≤ 0 := by exact_mod_cast hd_le
  omega

private lemma IsExcList.residual_last_zero {l : List ℕ} (hl : IsExcList l) {r : ℕ}
    (hr : r < l.length) : wordResidual (listWord l) r (l.length - 1) = 0 := by
  have hwlast := IsExcList.walk_last_minus_one hl
  obtain ⟨_, _, hpref⟩ := hl
  by_cases hrm : r = l.length - 1
  · subst r
    unfold wordResidual
    simp
  · have hrlt : r < l.length - 1 := by omega
    have hge := hpref r (by omega)
    rw [wordResidual, ite_eq_left hrlt]
    apply Int.toNat_of_nonpos
    have hinf : wordInf (listWord l) (r + 1) (l.length - 1) ≤
        wordWalk (listWord l) (l.length - 1) :=
      wordInf_le_of_mem (by omega) (le_refl _)
    omega

private lemma isTreeExcursion_word (c : Cactus) (hc : Cactus.Valid c) :
    BGW.IsTreeExcursion ((Cactus.word c).map (fun d : ℕ => (d : ℤ) - 1)) := by
  have hdeg := Cactus.degrees_toTree c hc
  rw [← hdeg]
  exact BGW.PlaneTree.isTreeExcursion_increments _

private lemma Cactus.isExcList_word (c : Cactus) (hc : Cactus.Valid c) :
    IsExcList (Cactus.word c) := by
  have hE := isTreeExcursion_word c hc
  refine ⟨Cactus.word_ne_nil c, ?_, ?_⟩
  · have hsum := hE.2.1
    have hmap := List.sum_map_sub_one (Cactus.word c)
    omega
  · intro i hi
    have hinc := hE.2.2 i (by simpa using hi)
    rw [wordWalk_listWord_eq_increments (Cactus.word c) i (le_of_lt hi)]
    exact hinc

private lemma getD_eq_zero_of_ge {l : List ℕ} {i : ℕ} (h : l.length ≤ i) :
    l.getD i 0 = 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
      cases i with
      | zero => simp at h
      | succ i =>
          rw [List.getD_cons_succ]
          exact ih (by simp at h; omega)

private lemma Cactus.isExcursionWord_word (c : Cactus) (hc : Cactus.Valid c) :
    IsExcursionWord (Cactus.word c).length (listWord (Cactus.word c)) := by
  have hl := Cactus.isExcList_word c hc
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    exact getD_eq_zero_of_ge hi
  · intro j hj
    exact hl.2.2 j hj
  · exact IsExcList.walk_length hl


private def blocksOff (B : List (List ℕ)) (j : ℕ) : ℕ :=
  ((B.take j).map List.length).sum

private def blocksStart (B : List (List ℕ)) (j : ℕ) : ℕ :=
  1 + blocksOff B j

private def blocksGet (B : List (List ℕ)) (j : ℕ) : List ℕ :=
  B.getD j []

private def blocksClamp (B : List (List ℕ)) (j s : ℕ) : ℕ :=
  min (s - blocksStart B j) ((blocksGet B j).length - 1)

private def wordCost (c : ℕ → ℝ → ℝ) (l : List ℕ) (s t : ℕ) : ℝ :=
  ∑ i ∈ Finset.range l.length, c (l.getD i 0) (residualGap (listWord l) s t i)

private lemma blocksOff_cons_succ (l : List ℕ) (B : List (List ℕ)) (j : ℕ) :
    blocksOff (l :: B) (j + 1) = l.length + blocksOff B j := by
  simp [blocksOff, List.take_succ_cons, List.map_cons, List.sum_cons]

private lemma blocksGet_cons_succ (l : List ℕ) (B : List (List ℕ)) (j : ℕ) :
    blocksGet (l :: B) (j + 1) = blocksGet B j := by
  simp [blocksGet]

private lemma blocksOff_full (B : List (List ℕ)) :
    blocksOff B B.length = B.flatten.length := by
  rw [blocksOff, List.take_length, ← List.length_flatten]

private lemma blocksOff_succ_eq (B : List (List ℕ)) {j : ℕ} (hj : j < B.length) :
    blocksOff B j + (B.getD j []).length = blocksOff B (j + 1) := by
  induction B generalizing j with
  | nil => simp at hj
  | cons l rest ih =>
      cases j with
      | zero => simp [blocksOff, List.getD]
      | succ j =>
          have hjlt : j < rest.length := by simpa using hj
          rw [blocksOff_cons_succ, blocksOff_cons_succ, List.getD_cons_succ, Nat.add_assoc, ih hjlt]

private lemma blocksOff_le_full (B : List (List ℕ)) {j : ℕ} (hj : j ≤ B.length) :
    blocksOff B j ≤ blocksOff B B.length := by
  induction B generalizing j with
  | nil => simp at hj; simp [blocksOff]
  | cons l rest ih =>
      cases j with
      | zero => simp [blocksOff]
      | succ j =>
          have hjlt : j ≤ rest.length := by simpa using hj
          rw [blocksOff_cons_succ l rest j]
          simp only [List.length_cons]
          rw [blocksOff_cons_succ l rest rest.length]
          exact Nat.add_le_add_left (ih hjlt) l.length

private lemma blocksOff_add_le_flatten_length (B : List (List ℕ)) {j : ℕ} (hj : j < B.length)
    {x : ℕ} (hx : x ≤ (B.getD j []).length) :
    blocksOff B j + x ≤ B.flatten.length := by
  have h1 : blocksOff B j + x ≤ blocksOff B j + (B.getD j []).length :=
    Nat.add_le_add_left hx _
  have h2 : blocksOff B j + (B.getD j []).length = blocksOff B (j + 1) :=
    blocksOff_succ_eq B hj
  have h3 : blocksOff B (j + 1) ≤ blocksOff B B.length :=
    blocksOff_le_full B (by omega)
  have h4 : blocksOff B B.length = B.flatten.length := blocksOff_full B
  omega

private lemma getD_append_left {α : Type*} {l₁ l₂ : List α} {i : ℕ} {d : α}
    (h : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem (l := l₁ ++ l₂) (d := d) (by simp; omega : i < (l₁ ++ l₂).length),
    List.getD_eq_getElem (l := l₁) (d := d) h, List.getElem_append_left h]

private lemma getD_append_right {α : Type*} (l₁ l₂ : List α) (i : ℕ) {d : α} :
    (l₁ ++ l₂).getD (l₁.length + i) d = l₂.getD i d := by
  by_cases hi : i < l₂.length
  · rw [List.getD_eq_getElem (l := l₁ ++ l₂) (d := d)
        (by simp; omega : l₁.length + i < (l₁ ++ l₂).length),
      List.getD_eq_getElem (l := l₂) (d := d) hi]
    rw [List.getElem_append_right (by omega : l₁.length ≤ l₁.length + i)]
    simp
  · rw [List.getD_eq_default (l := l₁ ++ l₂) (d := d) (by simp; omega),
      List.getD_eq_default (l := l₂) (d := d) (by omega)]

private lemma getD_flatten_block (B : List (List ℕ)) {j : ℕ} (hj : j < B.length) {r : ℕ}
    (hr : r < (B.getD j []).length) :
    B.flatten.getD (blocksOff B j + r) 0 = (B.getD j []).getD r 0 := by
  induction B generalizing j with
  | nil => simp at hj
  | cons l rest ih =>
      cases j with
      | zero =>
          simp only [blocksOff, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
            List.flatten_cons, List.getD_cons_zero]
          exact getD_append_left (l₂ := rest.flatten) hr
      | succ j =>
          have hjlt : j < rest.length := by simpa using hj
          have hr' : r < (rest.getD j []).length := by simpa [List.getD] using hr
          rw [blocksOff_cons_succ, List.flatten_cons, Nat.add_assoc, List.getD_cons_succ,
            getD_append_right]
          exact ih hjlt hr'

private lemma getD_cons_flatten_block (B : List (List ℕ)) {j : ℕ} (hj : j < B.length) {r : ℕ}
    (hr : r < (B.getD j []).length) :
    (B.length :: B.flatten).getD (1 + blocksOff B j + r) 0 = (B.getD j []).getD r 0 := by
  rw [show 1 + blocksOff B j + r = (blocksOff B j + r) + 1 by omega,
    List.getD_cons_succ, getD_flatten_block B hj hr]

private lemma wordWalk_append_left (u v : List ℕ) {i : ℕ} (hi : i ≤ u.length) :
    wordWalk (listWord (u ++ v)) i = wordWalk (listWord u) i := by
  rw [wordWalk_listWord, wordWalk_listWord, List.take_append_of_le_length hi]

private lemma wordWalk_append_right (u v : List ℕ) (i : ℕ) :
    wordWalk (listWord (u ++ v)) (u.length + i) =
      wordWalk (listWord u) u.length + wordWalk (listWord v) i := by
  rw [wordWalk_listWord, wordWalk_listWord, wordWalk_listWord,
    List.take_length_add_append, List.sum_append, List.take_length]
  push_cast
  ring

private lemma wordWalk_flatten_off (B : List (List ℕ))
    (hB : ∀ l ∈ B, IsExcList l) :
    ∀ (j : ℕ) (_ : j < B.length) (x : ℕ) (_ : x ≤ (B.getD j []).length),
      wordWalk (listWord B.flatten) (blocksOff B j + x) =
        -(j : ℤ) + wordWalk (listWord (B.getD j [])) x := by
  induction B with
  | nil => intro j hj; simp at hj
  | cons l rest ih =>
      intro j hj x hx
      cases j with
      | zero =>
          have hfl : (l :: rest).flatten = l ++ rest.flatten := rfl
          rw [blocksOff, List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add, hfl,
            wordWalk_append_left l rest.flatten (by simpa [List.getD] using hx)]
          simp [List.getD]
      | succ j =>
          have hjlt : j < rest.length := by simpa using hj
          have hrestB : ∀ u ∈ rest, IsExcList u := fun u hu => hB u (by simp [hu])
          have hl : IsExcList l := hB l (by simp)
          have hx' : x ≤ (rest.getD j []).length := by simpa [List.getD] using hx
          have hfl : (l :: rest).flatten = l ++ rest.flatten := rfl
          rw [blocksOff_cons_succ, hfl]
          have hidx : l.length + blocksOff rest j + x = l.length + (blocksOff rest j + x) := by omega
          rw [hidx, wordWalk_append_right l rest.flatten (blocksOff rest j + x)]
          rw [IsExcList.walk_length hl, ih hrestB j hjlt x hx', List.getD_cons_succ]
          push_cast
          ring

private lemma wordWalk_cons_flatten (B : List (List ℕ)) (q : ℕ) :
    wordWalk (listWord (B.length :: B.flatten)) (1 + q) =
      ((B.length : ℤ) - 1) + wordWalk (listWord B.flatten) q := by
  rw [show 1 + q = q + 1 by omega, wordWalk_listWord, List.take_succ_cons,
    List.sum_cons, wordWalk_listWord]
  push_cast
  ring

private lemma wordWalk_cons_flatten_block (B : List (List ℕ))
    (hB : ∀ l ∈ B, IsExcList l) {j : ℕ} (hj : j < B.length) {x : ℕ}
    (hx : x ≤ (B.getD j []).length) :
    wordWalk (listWord (B.length :: B.flatten)) (1 + blocksOff B j + x) =
      ((B.length : ℤ) - 1 - (j : ℤ)) + wordWalk (listWord (B.getD j [])) x := by
  rw [show 1 + blocksOff B j + x = 1 + (blocksOff B j + x) by omega,
    wordWalk_cons_flatten, wordWalk_flatten_off B hB j hj x hx]
  ring

private lemma wordInf_le_self (k : ℕ → ℕ) (a b : ℕ) : wordInf k a b ≤ wordWalk k b :=
  Finset.inf'_le (wordWalk k) (Finset.mem_insert_self b (Finset.Icc a b))

private lemma le_wordInf {k : ℕ → ℕ} {a b : ℕ} {m : ℤ}
    (h : ∀ j ∈ insert b (Finset.Icc a b), m ≤ wordWalk k j) : m ≤ wordInf k a b :=
  Finset.le_inf' (Finset.insert_nonempty _ _) (wordWalk k) h

private lemma exists_mem_eq_inf' {β : Type*} (s : Finset β) (hs : s.Nonempty)
    (f : β → ℤ) : ∃ b ∈ s, f b = s.inf' hs f := by
  refine Finset.inf'_induction (p := fun a => ∃ b ∈ s, f b = a) hs f ?_ ?_
  · intro a₁ ha₁ a₂ ha₂
    rcases ha₁ with ⟨b, hb, rfl⟩
    rcases ha₂ with ⟨c, hc, rfl⟩
    rcases le_total (f b) (f c) with h | h
    · exact ⟨b, hb, by simp [min_eq_left h]⟩
    · exact ⟨c, hc, by simp [min_eq_right h]⟩
  · intro b hb
    exact ⟨b, hb, rfl⟩

private lemma wordInf_shift {l : List ℕ} {w : ℕ → ℕ} {a : ℕ} {base : ℤ} {m : ℕ}
    (hw : ∀ y ≤ m, wordWalk w (a + y) = base + wordWalk (listWord l) y)
    {u v : ℕ} (huv : u ≤ v) (hvm : v ≤ m) :
    wordInf w (a + u) (a + v) = base + wordInf (listWord l) u v := by
  apply le_antisymm
  · obtain ⟨y, hy, hyeq⟩ := exists_mem_eq_inf' (insert v (Finset.Icc u v))
      (Finset.insert_nonempty _ _) (wordWalk (listWord l))
    have hy_bounds : u ≤ y ∧ y ≤ v := by
      rcases Finset.mem_insert.mp hy with hyv | hyI
      · rw [hyv]; exact ⟨huv, le_refl v⟩
      · exact Finset.mem_Icc.mp hyI
    have hy_m : y ≤ m := le_trans hy_bounds.2 hvm
    have hle : wordInf w (a + u) (a + v) ≤ wordWalk w (a + y) :=
      wordInf_le_of_mem (by omega) (by omega)
    rw [hw y hy_m, hyeq] at hle
    exact hle
  · apply le_wordInf
    intro j hj
    rcases Finset.mem_insert.mp hj with hjv | hjI
    · rw [hjv, hw v hvm]
      have hle : wordInf (listWord l) u v ≤ wordWalk (listWord l) v :=
        wordInf_le_of_mem huv (le_refl v)
      omega
    · have hI := Finset.mem_Icc.mp hjI
      have hj_eq : j = a + (j - a) := by omega
      have hy_m : j - a ≤ m := by omega
      rw [hj_eq, hw (j - a) hy_m]
      have hle : wordInf (listWord l) u v ≤ wordWalk (listWord l) (j - a) :=
        wordInf_le_of_mem (show u ≤ j - a by omega) (show j - a ≤ v by omega)
      omega

private lemma residual_block {l : List ℕ} (hl : IsExcList l) {w : ℕ → ℕ} {a : ℕ} {base : ℤ}
    (hw : ∀ x ≤ l.length, wordWalk w (a + x) = base + wordWalk (listWord l) x)
    {r : ℕ} (hr : r < l.length) (b : ℕ) :
    wordResidual w (a + r) b =
      wordResidual (listWord l) r (min (b - a) (l.length - 1)) := by
  have hm : 0 < l.length := IsExcList.length_pos hl
  by_cases hb : a + r < b
  · by_cases hcase : b < a + l.length
    · have hx : b - a ≤ l.length - 1 := by omega
      have hba : r < b - a := by omega
      have hmin : r < min (b - a) (l.length - 1) := by omega
      have hshift := wordInf_shift hw (u := r + 1) (v := b - a) (by omega) (by omega)
      have hmin_eq : min (b - a) (l.length - 1) = b - a := min_eq_left hx
      have hL : wordInf w (a + r + 1) b = wordInf w (a + (r + 1)) (a + (b - a)) := by
        conv_lhs =>
          rw [show a + r + 1 = a + (r + 1) by omega, show b = a + (b - a) by omega]
      rw [wordResidual, ite_eq_left hb, wordResidual, ite_eq_left hmin, hmin_eq, hL, hshift]
      have hw_r : wordWalk w (a + r) = base + wordWalk (listWord l) r := hw r (le_of_lt hr)
      rw [hw_r]
      congr 1
      ring
    · have hge : a + l.length ≤ b := by omega
      have hmin_eq : min (b - a) (l.length - 1) = l.length - 1 := by
        have : l.length - 1 ≤ b - a := by omega
        exact min_eq_right this
      rw [wordResidual, ite_eq_left hb, hmin_eq, IsExcList.residual_last_zero hl hr]
      apply Int.toNat_of_nonpos
      have hinf : wordInf w (a + r + 1) b ≤ wordWalk w (a + l.length) :=
        wordInf_le_of_mem (show a + r + 1 ≤ a + l.length by omega) hge
      have hend : wordWalk w (a + l.length) = base - 1 := by
        rw [hw l.length le_rfl, IsExcList.walk_length hl]
        ring
      have hstart : wordWalk w (a + r) = base + wordWalk (listWord l) r := hw r (le_of_lt hr)
      have hnonneg : 0 ≤ wordWalk (listWord l) r := hl.2.2 r hr
      omega
  · have hmin : min (b - a) (l.length - 1) ≤ r := by
      have h1 : b - a ≤ r := by omega
      exact le_trans (min_le_left _ _) h1
    rw [wordResidual, ite_eq_right hb, wordResidual,
      ite_eq_right (by omega : ¬ r < min (b - a) (l.length - 1))]

private lemma residualGap_block (B : List (List ℕ)) (hB : ∀ l ∈ B, IsExcList l)
    {j : ℕ} (hj : j < B.length) {r : ℕ} (hr : r < (B.getD j []).length) (s t : ℕ) :
    residualGap (listWord (B.length :: B.flatten)) s t (1 + blocksOff B j + r) =
      residualGap (listWord (B.getD j [])) (blocksClamp B j s) (blocksClamp B j t) r := by
  have hmem : B.getD j [] ∈ B := by
    rw [List.getD_eq_getElem (l := B) (d := []) hj]
    exact List.getElem_mem hj
  have hl : IsExcList (B.getD j []) := hB _ hmem
  have hres_s := residual_block hl (w := listWord (B.length :: B.flatten))
    (a := 1 + blocksOff B j) (base := (B.length : ℤ) - 1 - j)
    (by intro x hx; exact wordWalk_cons_flatten_block B hB hj hx) hr s
  have hres_t := residual_block hl (w := listWord (B.length :: B.flatten))
    (a := 1 + blocksOff B j) (base := (B.length : ℤ) - 1 - j)
    (by intro x hx; exact wordWalk_cons_flatten_block B hB hj hx) hr t
  unfold residualGap
  rw [hres_s, hres_t]
  rfl

private lemma sum_range_flatten_aux (B : List (List ℕ)) (f : ℕ → ℝ) :
    ∀ base : ℕ,
      ∑ i ∈ Finset.range B.flatten.length, f (base + i) =
        ∑ j ∈ Finset.range B.length,
          ∑ r ∈ Finset.range (B.getD j []).length, f (base + blocksOff B j + r) := by
  induction B with
  | nil => intro base; simp
  | cons l rest ih =>
      intro base
      rw [List.flatten_cons, List.length_append, Finset.sum_range_add]
      rw [show (l :: rest).length = rest.length + 1 by simp, sum_range_succ_shift]
      congr 1
      simp only [List.getD_cons_succ, blocksOff_cons_succ]
      rw [show (∑ x ∈ Finset.range rest.flatten.length, f (base + (l.length + x))) =
          ∑ x ∈ Finset.range rest.flatten.length, f (base + l.length + x) by
        apply Finset.sum_congr rfl
        intro x hx
        congr 1
        omega]
      simpa [Nat.add_assoc] using ih (base + l.length)

private lemma cost_decompose (B : List (List ℕ)) (hB : ∀ l ∈ B, IsExcList l)
    (c : ℕ → ℝ → ℝ) (s t : ℕ) :
    wordCost c (B.length :: B.flatten) s t =
      c (B.length) (residualGap (listWord (B.length :: B.flatten)) s t 0) +
        ∑ j ∈ Finset.range B.length,
          wordCost c (B.getD j []) (blocksClamp B j s) (blocksClamp B j t) := by
  unfold wordCost
  rw [show (B.length :: B.flatten).length = 1 + B.flatten.length by
        rw [List.length_cons]; omega]
  rw [show 1 + B.flatten.length = B.flatten.length + 1 by omega, sum_range_succ_shift]
  congr 1
  let g : ℕ → ℝ := fun i =>
    c ((B.length :: B.flatten).getD i 0)
      (residualGap (listWord (B.length :: B.flatten)) s t i)
  have h := sum_range_flatten_aux B g 1
  rw [show (∑ i ∈ Finset.range B.flatten.length, g (i + 1)) =
      ∑ i ∈ Finset.range B.flatten.length, g (1 + i) by
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    omega]
  rw [h]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < B.length := Finset.mem_range.mp hj
  apply Finset.sum_congr rfl
  intro r hr
  have hrlt : r < (B.getD j []).length := Finset.mem_range.mp hr
  simp only [g]
  rw [getD_cons_flatten_block B hjlt hrlt, residualGap_block B hB hjlt hrlt s t]


private lemma CactusList.toList_mirrorAux (cs : CactusList) :
    ∀ acc, (CactusList.mirrorAux cs acc).toList =
      (cs.toList.map Cactus.mirror).reverse ++ acc.toList := by
  refine CactusList.ind
    (motive := fun cs => ∀ acc, (CactusList.mirrorAux cs acc).toList =
      (cs.toList.map Cactus.mirror).reverse ++ acc.toList) ?_ ?_ cs
  · intro acc; rfl
  · intro c cs ih acc
    rw [CactusList.mirrorAux, ih (CactusList.cons (Cactus.mirror c) acc)]
    simp [CactusList.toList, List.append_assoc]

private lemma CactusList.mirror_toList (cs : CactusList) :
    (CactusList.mirrorAux cs CactusList.nil).toList =
      (cs.toList.map Cactus.mirror).reverse := by
  simpa [CactusList.toList] using CactusList.toList_mirrorAux cs CactusList.nil

private lemma CactusList.words_mirrorAux (cs : CactusList) :
    CactusList.words (CactusList.mirrorAux cs CactusList.nil) =
      ((cs.toList.map (fun c => Cactus.word (Cactus.mirror c))).reverse).flatten := by
  rw [CactusList.words_eq_flatten, CactusList.mirror_toList, List.map_reverse]
  simp only [List.map_map]
  rfl

private lemma Cactus.word_mirror_cons (k : ℕ) (cs : CactusList) (rest : Cactus) :
    Cactus.word (Cactus.mirror (Cactus.cons k cs rest)) =
      (Cactus.word (Cactus.mirror rest)).dropLast ++
        (k :: (((cs.toList.map (fun c => Cactus.word (Cactus.mirror c))).reverse).flatten ++ [0])) := by
  rw [Cactus.mirror, Cactus.word_append, Cactus.word, CactusList.words_mirrorAux]
  simp [Cactus.word]

private lemma Cactus.word_mirror_length (c : Cactus) :
    (Cactus.word (Cactus.mirror c)).length = (Cactus.word c).length := by
  refine (Cactus.mutual_induction
    (motiveC := fun c => (Cactus.word (Cactus.mirror c)).length = (Cactus.word c).length)
    (motiveL := fun cs => ∀ acc, (CactusList.words (CactusList.mirrorAux cs acc)).length =
      (CactusList.words cs).length + (CactusList.words acc).length) ?_ ?_ ?_ ?_).1 c
  · rfl
  · intro k cs rest hcs hrest
    have hlenR : (Cactus.word (Cactus.mirror rest)).length =
        (Cactus.word rest).length := hrest
    have hlenM : (Cactus.word (Cactus.mirror rest)).dropLast.length =
        (Cactus.word rest).length - 1 := by
      rw [List.length_dropLast, hlenR]
    have hlenC : (CactusList.words (CactusList.mirrorAux cs CactusList.nil)).length =
        (CactusList.words cs).length := by
      have := hcs CactusList.nil
      simpa [CactusList.words] using this
    rw [Cactus.mirror, Cactus.word_append]
    simp only [Cactus.word, List.length_append, List.length_cons,
      List.length_nil, hlenM, hlenC]
    have hpos : 0 < (Cactus.word rest).length := List.length_pos_of_ne_nil (Cactus.word_ne_nil rest)
    omega
  · intro acc
    simp [CactusList.mirrorAux, CactusList.words]
  · intro c cs hc hcs acc
    rw [CactusList.mirrorAux, hcs (CactusList.cons (Cactus.mirror c) acc)]
    simp only [CactusList.words, List.length_append]
    rw [hc]
    ac_rfl

private lemma getD_reverse {α : Type*} (l : List α) {i : ℕ} (h : i < l.length) (d : α) :
    l.reverse.getD i d = l.getD (l.length - 1 - i) d := by
  rw [List.getD_eq_getElem (l := l.reverse) (d := d) (by simpa using h),
    List.getD_eq_getElem (l := l) (d := d) (by omega)]
  simp

private lemma getD_dropLast {α : Type*} (l : List α) {j : ℕ}
    (hj : j < l.dropLast.length) (d : α) :
    l.dropLast.getD j d = l.getD j d := by
  have hne : l ≠ [] := by
    intro h; rw [h] at hj; simp at hj
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  exact (getD_append_left (l₁ := l.dropLast) (l₂ := [l.getLast hne]) hj).symm

private lemma getD_dropLast_reverse (RB : List (List ℕ)) {k j : ℕ}
    (hRBlen : RB.length = k) (hj : j < k - 1) :
    (RB.dropLast.reverse ++ [[0]]).getD (k - 2 - j) [] = RB.getD j [] := by
  have hidx : k - 2 - j < RB.dropLast.length := by
    rw [List.length_dropLast, hRBlen]; omega
  have htake : (RB.dropLast.reverse ++ [[0]]).getD (k - 2 - j) [] =
      RB.dropLast.reverse.getD (k - 2 - j) [] :=
    getD_append_left (l₁ := RB.dropLast.reverse) (l₂ := [[0]])
      (by rw [List.length_reverse]; exact hidx)
  rw [htake, getD_reverse (RB.dropLast) hidx []]
  have hsub : RB.dropLast.length - 1 - (k - 2 - j) = j := by
    rw [List.length_dropLast, hRBlen]; omega
  rw [hsub]
  exact getD_dropLast RB (by rw [List.length_dropLast, hRBlen]; omega) []

private lemma sum_take_add_sum_drop' (l : List ℕ) {a b : ℕ} (hab : a ≤ b) :
    (l.take a).sum + ((l.take b).drop a).sum = (l.take b).sum := by
  have h := congrArg List.sum (List.take_append_drop a (l.take b))
  rw [List.sum_append, List.take_take, Nat.min_eq_left hab] at h
  exact h

private lemma blocksOff_reflect_sum (B RB : List (List ℕ)) {k j : ℕ}
    (hBlen : B.length = k) (hRBlen : RB.length = k)
    (hlen : ∀ i < k, (B.getD i []).length = (RB.getD i []).length)
    (hj : j < k - 1) :
    blocksOff B (j + 1) + blocksOff (RB.dropLast.reverse ++ [[0]]) (k - 2 - j) =
      blocksOff B (k - 1) := by
  let lB := B.map List.length
  let lR := RB.map List.length
  have hlenB : lB.length = k := by simp [lB, hBlen]
  have hlenR : lR.length = k := by simp [lR, hRBlen]
  have hmap : lB = lR := by
    apply List.ext_getElem
    · simp [hlenB, hlenR]
    · intro i hiB hiR
      have hi : i < k := by simpa [hlenB] using hiB
      simp only [lB, lR, List.getElem_map]
      have hBi : B.getD i [] = B[i]'(by simpa [hBlen] using hi) :=
        List.getD_eq_getElem (l := B) (d := []) (by simpa [hBlen] using hi)
      have hRi : RB.getD i [] = RB[i]'(by simpa [hRBlen] using hi) :=
        List.getD_eq_getElem (l := RB) (d := []) (by simpa [hRBlen] using hi)
      rw [← hBi, ← hRi]
      exact hlen i hi
  have hblocksB1 : blocksOff B (j + 1) = (lR.take (j + 1)).sum := by
    rw [blocksOff, List.map_take]
    change (lB.take (j + 1)).sum = (lR.take (j + 1)).sum
    rw [hmap]
  have hblocksBk : blocksOff B (k - 1) = (lR.take (k - 1)).sum := by
    rw [blocksOff, List.map_take]
    change (lB.take (k - 1)).sum = (lR.take (k - 1)).sum
    rw [hmap]
  have hblocksD : blocksOff (RB.dropLast.reverse ++ [[0]]) (k - 2 - j) =
      ((lR.take (k - 1)).drop (j + 1)).sum := by
    rw [blocksOff]
    have hlen_rev : k - 2 - j ≤ (RB.dropLast.reverse).length := by
      rw [List.length_reverse, List.length_dropLast, hRBlen]; omega
    rw [List.take_append_of_le_length hlen_rev, List.take_reverse]
    have hsub : RB.dropLast.length - (k - 2 - j) = j + 1 := by
      rw [List.length_dropLast, hRBlen]; omega
    rw [hsub, List.map_reverse, List.sum_reverse]
    have hdrop : RB.dropLast.drop (j + 1) = (RB.drop (j + 1)).take (k - 1 - (j + 1)) := by
      rw [show RB.dropLast = RB.take (k - 1) from by
        rw [show RB.dropLast = RB.take (RB.length - 1) from List.dropLast_eq_take, hRBlen]]
      rw [List.drop_take]
    rw [hdrop, List.map_take, List.map_drop]
    change ((lR.drop (j + 1)).take (k - 1 - (j + 1))).sum =
      ((lR.take (k - 1)).drop (j + 1)).sum
    rw [List.drop_take]
  rw [hblocksB1, hblocksBk, hblocksD]
  exact sum_take_add_sum_drop' lR (a := j + 1) (b := k - 1) (by omega)

private lemma clamp_reflect_arith {A M s : ℕ} (hM : 1 ≤ M) :
    min (A + M - 1 - s) (M - 1) = M - 1 - min (s - A) (M - 1) := by
  by_cases h1 : s ≤ A
  · have hs0 : s - A = 0 := Nat.sub_eq_zero_of_le h1
    have hle : M - 1 ≤ A + M - 1 - s := by omega
    rw [hs0, min_eq_right hle, min_eq_left (Nat.zero_le (M - 1)), Nat.sub_zero]
  · have hA : A < s := by omega
    by_cases h2 : s ≤ A + M - 1
    · have hle : A + M - 1 - s ≤ M - 1 := by omega
      have hge : s - A ≤ M - 1 := by omega
      rw [min_eq_left hle, min_eq_left hge]
      omega
    · have h2' : A + M - 1 < s := by omega
      have hs0 : A + M - 1 - s = 0 := Nat.sub_eq_zero_of_le (le_of_lt h2')
      have hge : M - 1 ≤ s - A := by omega
      rw [hs0, min_eq_left (Nat.zero_le (M - 1)), min_eq_right hge, Nat.sub_self]

private lemma blocksClamp_reflect (B RB : List (List ℕ)) {k j : ℕ}
    (hBlen : B.length = k) (hRBlen : RB.length = k)
    (hlen : ∀ i < k, (B.getD i []).length = (RB.getD i []).length)
    (hj : j < k - 1) (hM : 1 ≤ (B.getD j []).length) (s : ℕ) :
    blocksClamp (RB.dropLast.reverse ++ [[0]]) (k - 2 - j) (blocksStart B (k - 1) - s) =
      (B.getD j []).length - 1 - blocksClamp B j s := by
  let D := RB.dropLast.reverse ++ [[0]]
  have hgetD : D.getD (k - 2 - j) [] = RB.getD j [] :=
    getD_dropLast_reverse RB hRBlen hj
  have hlenD : (D.getD (k - 2 - j) []).length = (B.getD j []).length := by
    rw [hgetD]
    exact (hlen j (by omega)).symm
  have hjB : j < B.length := by omega
  have hsum : blocksOff B (j + 1) + blocksOff D (k - 2 - j) = blocksOff B (k - 1) :=
    blocksOff_reflect_sum B RB hBlen hRBlen hlen hj
  have hsucc : blocksOff B (j + 1) = blocksOff B j + (B.getD j []).length := by
    rw [← blocksOff_succ_eq B hjB]
  have hstart : blocksStart B (k - 1) = blocksStart B j + (B.getD j []).length +
      blocksOff D (k - 2 - j) := by
    unfold blocksStart
    omega
  dsimp only [blocksClamp]
  change min ((blocksStart B (k - 1) - s) - blocksStart D (k - 2 - j))
      ((D.getD (k - 2 - j) []).length - 1) =
    (B.getD j []).length - 1 - min (s - blocksStart B j) ((B.getD j []).length - 1)
  rw [hstart, hlenD]
  have hstartD : blocksStart D (k - 2 - j) = 1 + blocksOff D (k - 2 - j) := rfl
  rw [hstartD]
  have hsub : ((blocksStart B j + (B.getD j []).length + blocksOff D (k - 2 - j)) - s) -
      (1 + blocksOff D (k - 2 - j)) =
      blocksStart B j + (B.getD j []).length - 1 - s := by omega
  rw [hsub]
  exact clamp_reflect_arith hM

private lemma wordResidual_congr_walk {f g : ℕ → ℕ} {i b : ℕ}
    (h : ∀ j ≤ b, wordWalk f j = wordWalk g j) :
    wordResidual f i b = wordResidual g i b := by
  by_cases hib : i < b
  · rw [wordResidual, ite_eq_left hib, wordResidual, ite_eq_left hib]
    have hinf : wordInf f (i + 1) b = wordInf g (i + 1) b := by
      apply le_antisymm
      · apply le_wordInf
        intro j hj
        have hjb : j ≤ b := by
          rcases Finset.mem_insert.mp hj with hj_eq | hjI
          · rw [hj_eq]
          · exact (Finset.mem_Icc.mp hjI).2
        have hja : i + 1 ≤ j := by
          rcases Finset.mem_insert.mp hj with hj_eq | hjI
          · rw [hj_eq]; omega
          · exact (Finset.mem_Icc.mp hjI).1
        rw [← h j hjb]
        exact wordInf_le_of_mem hja hjb
      · apply le_wordInf
        intro j hj
        have hjb : j ≤ b := by
          rcases Finset.mem_insert.mp hj with hj_eq | hjI
          · rw [hj_eq]
          · exact (Finset.mem_Icc.mp hjI).2
        have hja : i + 1 ≤ j := by
          rcases Finset.mem_insert.mp hj with hj_eq | hjI
          · rw [hj_eq]; omega
          · exact (Finset.mem_Icc.mp hjI).1
        rw [h j hjb]
        exact wordInf_le_of_mem hja hjb
    rw [hinf, h i (le_of_lt hib)]
  · rw [wordResidual, ite_eq_right hib, wordResidual, ite_eq_right hib]

private lemma wordResidual_append_prefix {pre after : List ℕ}
    (hpre : wordWalk (listWord pre) pre.length = 0)
    {i : ℕ} (b : ℕ) :
    wordResidual (listWord (pre ++ after)) (pre.length + i) b =
      wordResidual (listWord after) i (b - pre.length) := by
  by_cases hb : pre.length + i < b
  · have hq : i < b - pre.length := by omega
    have hshift := wordInf_shift (l := after) (w := listWord (pre ++ after)) (a := pre.length)
      (base := 0) (m := b - pre.length)
      (fun y _ => by rw [wordWalk_append_right, hpre, zero_add])
      (u := i + 1) (v := b - pre.length) (by omega) (le_refl _)
    have hL : wordInf (listWord (pre ++ after)) (pre.length + i + 1) b =
        wordInf (listWord after) (i + 1) (b - pre.length) := by
      conv_lhs =>
        rw [show pre.length + i + 1 = pre.length + (i + 1) by omega,
          show b = pre.length + (b - pre.length) by omega]
      simpa using hshift
    have hw_i : wordWalk (listWord (pre ++ after)) (pre.length + i) =
        wordWalk (listWord after) i := by
      rw [wordWalk_append_right, hpre, zero_add]
    rw [wordResidual, ite_eq_left hb, wordResidual, ite_eq_left hq, hL, hw_i]
  · have hni : ¬ i < b - pre.length := by omega
    rw [wordResidual, ite_eq_right hb, wordResidual, ite_eq_right hni]

private lemma IsExcList.eq_dropLast_append_zero {l : List ℕ} (hl : IsExcList l) :
    l = l.dropLast ++ [0] := by
  have hne : l ≠ [] := hl.1
  have hlast : l.getLast hne = 0 := by
    rw [List.getLast_eq_getElem hne]
    have hidx : l.length - 1 < l.length := by
      have := IsExcList.length_pos hl; omega
    rw [← List.getD_eq_getElem (l := l) (d := 0) hidx]
    exact IsExcList.last_degree_zero hl
  conv_lhs => rw [← List.dropLast_append_getLast hne]
  rw [hlast]

private lemma wordWalk_prefix {l : List ℕ} {k y : ℕ} (hyk : y ≤ k) :
    wordWalk (listWord l) y = wordWalk (listWord (l.take k)) y := by
  rw [wordWalk_listWord, wordWalk_listWord, List.take_take, Nat.min_eq_left hyk]

private lemma IsExcList.walk_dropLast {l : List ℕ} (hl : IsExcList l) :
    wordWalk (listWord l.dropLast) l.dropLast.length = 0 := by
  have hlen : l.dropLast.length = l.length - 1 := by simp
  rw [hlen, show l.dropLast = l.take (l.length - 1) from List.dropLast_eq_take,
    ← wordWalk_prefix (l := l) (k := l.length - 1) (y := l.length - 1) (le_refl _)]
  exact IsExcList.walk_last_minus_one hl

private lemma wordResidual_append_dropLast {R after : List ℕ} (hR : IsExcList R)
    {i : ℕ} (hi : i < R.dropLast.length) (b : ℕ) :
    wordResidual (listWord (R.dropLast ++ after)) i b =
      wordResidual (listWord R) i (min b R.dropLast.length) := by
  have hneR : R ≠ [] := hR.1
  have hprefR : ∀ i < R.length, 0 ≤ wordWalk (listWord R) i := hR.2.2
  have hpre : wordWalk (listWord R.dropLast) R.dropLast.length = 0 := IsExcList.walk_dropLast hR
  have hlenR : R.dropLast.length = R.length - 1 := by simp
  have hRtake : R.dropLast = R.take R.dropLast.length := by
    rw [hlenR]; exact List.dropLast_eq_take
  by_cases hb : b ≤ R.dropLast.length
  · have hmin : min b R.dropLast.length = b := min_eq_left hb
    rw [hmin]
    apply wordResidual_congr_walk
    intro j hj
    have hjpre : j ≤ R.dropLast.length := le_trans hj hb
    rw [wordWalk_append_left _ _ hjpre, hRtake,
      ← wordWalk_prefix (l := R) (k := R.dropLast.length) (y := j) (le_trans hj hb)]
  · have hbge : R.dropLast.length < b := lt_of_not_ge hb
    have hmin : min b R.dropLast.length = R.dropLast.length :=
      min_eq_right (le_of_lt hbge)
    rw [hmin]
    have hL0 : wordResidual (listWord (R.dropLast ++ after)) i b = 0 := by
      by_cases hib : i < b
      · rw [wordResidual, ite_eq_left hib]
        apply Int.toNat_of_nonpos
        have hinf : wordInf (listWord (R.dropLast ++ after)) (i + 1) b ≤
            wordWalk (listWord (R.dropLast ++ after)) R.dropLast.length :=
          wordInf_le_of_mem (by omega) (le_of_lt hbge)
        have hWpre : wordWalk (listWord (R.dropLast ++ after)) R.dropLast.length = 0 := by
          rw [wordWalk_append_left _ _ (le_refl _), hpre]
        have hWi : wordWalk (listWord (R.dropLast ++ after)) i =
            wordWalk (listWord R.dropLast) i :=
          wordWalk_append_left _ _ (le_of_lt hi)
        have hnonneg : 0 ≤ wordWalk (listWord (R.dropLast ++ after)) i := by
          rw [hWi, hRtake, ← wordWalk_prefix (l := R) (k := R.dropLast.length) (y := i)
            (le_of_lt hi)]
          exact hprefR i (by omega)
        omega
      · rw [wordResidual, ite_eq_right hib]
    have hR0 : wordResidual (listWord R) i R.dropLast.length = 0 := by
      rw [hlenR]
      exact IsExcList.residual_last_zero hR (by omega)
    rw [hL0, hR0]

private lemma wordCost_dropLast_append {R after : List ℕ} (hR : IsExcList R)
    (q : ℕ → ℝ → ℝ) (S T : ℕ) :
    wordCost q (R.dropLast ++ after) S T =
      (wordCost q R (min S R.dropLast.length) (min T R.dropLast.length) - q 0 0) +
        wordCost q after (S - R.dropLast.length) (T - R.dropLast.length) := by
  let pre := R.dropLast
  let m := pre.length
  have hm : m = R.dropLast.length := rfl
  have hRext : R = pre ++ [0] := IsExcList.eq_dropLast_append_zero hR
  have hpre0 : wordWalk (listWord pre) m = 0 := by
    rw [hm]; exact IsExcList.walk_dropLast hR
  have hlenR : R.length = m + 1 := by
    rw [hRext, List.length_append]; simp [m]
  have hsplit : wordCost q (pre ++ after) S T =
      (∑ i ∈ Finset.range m, q ((pre ++ after).getD i 0)
          (residualGap (listWord (pre ++ after)) S T i)) +
        (∑ j ∈ Finset.range after.length, q ((pre ++ after).getD (m + j) 0)
          (residualGap (listWord (pre ++ after)) S T (m + j))) := by
    unfold wordCost
    rw [List.length_append]
    exact Finset.sum_range_add _ m after.length
  have hfirst : (∑ i ∈ Finset.range m, q ((pre ++ after).getD i 0)
        (residualGap (listWord (pre ++ after)) S T i)) =
      ∑ i ∈ Finset.range m, q (R.getD i 0)
        (residualGap (listWord R) (min S R.dropLast.length) (min T R.dropLast.length) i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have him : i < m := Finset.mem_range.mp hi
    have himR : i < R.dropLast.length := by rw [← hm]; exact him
    have hget : (pre ++ after).getD i 0 = R.getD i 0 := by
      rw [getD_append_left (l₁ := pre) (l₂ := after) him, hRext]
      exact (getD_append_left (l₁ := pre) (l₂ := [0]) him).symm
    rw [hget]
    unfold residualGap
    rw [wordResidual_append_dropLast hR himR S, wordResidual_append_dropLast hR himR T]
  have hlastget : R.getD m 0 = 0 := by
    have hm_pre : m = pre.length := rfl
    rw [hRext, hm_pre, show pre.length = pre.length + 0 by omega,
      getD_append_right (l₁ := pre) (l₂ := [0]) 0]
    simp
  have hlastgap : residualGap (listWord R) (min S R.dropLast.length)
      (min T R.dropLast.length) m = 0 := by
    unfold residualGap
    have hS : wordResidual (listWord R) m (min S R.dropLast.length) = 0 := by
      rw [hm]
      unfold wordResidual
      rw [ite_eq_right (by omega : ¬ R.dropLast.length < min S R.dropLast.length)]
    have hT : wordResidual (listWord R) m (min T R.dropLast.length) = 0 := by
      rw [hm]
      unfold wordResidual
      rw [ite_eq_right (by omega : ¬ R.dropLast.length < min T R.dropLast.length)]
    rw [hS, hT]
    simp
  have hRcost : wordCost q R (min S R.dropLast.length) (min T R.dropLast.length) =
      (∑ i ∈ Finset.range m, q (R.getD i 0)
        (residualGap (listWord R) (min S R.dropLast.length) (min T R.dropLast.length) i)) + q 0 0 := by
    unfold wordCost
    rw [← hm, hlenR, Finset.sum_range_succ, hlastget, hlastgap]
  have htail : (∑ j ∈ Finset.range after.length, q ((pre ++ after).getD (m + j) 0)
        (residualGap (listWord (pre ++ after)) S T (m + j))) =
      wordCost q after (S - m) (T - m) := by
    unfold wordCost
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < after.length := Finset.mem_range.mp hj
    have hget : (pre ++ after).getD (m + j) 0 = after.getD j 0 := by
      rw [getD_append_right (l₁ := pre) (l₂ := after)]
    rw [hget]
    unfold residualGap
    rw [wordResidual_append_prefix (pre := pre) (after := after) hpre0 S,
      wordResidual_append_prefix (pre := pre) (after := after) hpre0 T]
  rw [hsplit, hfirst, htail, hRcost]
  have hm_eq : m = R.dropLast.length := hm
  rw [hm_eq]
  ring


private lemma getD_mem_of_lt {α : Type*} {L : List α} {j : ℕ} (hj : j < L.length) (d : α) :
    L.getD j d ∈ L := by
  rw [List.getD_eq_getElem (l := L) (d := d) hj]
  exact List.getElem_mem hj

private lemma blocksOff_reverse_full (L : List (List ℕ)) :
    blocksOff L.reverse L.length = blocksOff L L.length := by
  conv_lhs => rw [← List.length_reverse]
  rw [blocksOff_full, blocksOff_full, List.length_flatten, List.length_flatten,
    List.map_reverse, List.sum_reverse]

private lemma blocksOff_congr (B RB : List (List ℕ)) {m : ℕ}
    (hBm : m ≤ B.length) (hRm : m ≤ RB.length)
    (hlen : ∀ i < m, (B.getD i []).length = (RB.getD i []).length) :
    blocksOff B m = blocksOff RB m := by
  induction m with
  | zero => simp [blocksOff]
  | succ m ih =>
      have hBlt : m < B.length := by omega
      have hRlt : m < RB.length := by omega
      rw [← blocksOff_succ_eq B hBlt, ← blocksOff_succ_eq RB hRlt,
        ih (by omega) (by omega) (fun i hi => hlen i (by omega)), hlen m (by omega)]

private lemma blocksOff_D_prefix (B RB : List (List ℕ)) {k : ℕ}
    (hBlen : B.length = k) (hRBlen : RB.length = k) (hk : 1 ≤ k)
    (hlen : ∀ i < k, (B.getD i []).length = (RB.getD i []).length) :
    blocksOff (RB.dropLast.reverse ++ [[0]]) (k - 1) = blocksOff B (k - 1) := by
  have hRBdrop_len : RB.dropLast.length = k - 1 := by
    rw [List.length_dropLast, hRBlen]
  have hBdrop_len : B.dropLast.length = k - 1 := by
    rw [List.length_dropLast, hBlen]
  have hBo : blocksOff B (k - 1) = blocksOff B.dropLast B.dropLast.length := by
    rw [blocksOff, show k - 1 = B.length - 1 by omega, ← List.dropLast_eq_take,
      ← List.length_flatten, blocksOff_full]
  have hRo : blocksOff RB.dropLast RB.dropLast.length =
      (RB.dropLast.reverse).flatten.length := by
    rw [blocksOff_full, List.length_flatten, List.length_flatten,
      List.map_reverse, List.sum_reverse]
  have hDoff : blocksOff (RB.dropLast.reverse ++ [[0]]) (k - 1) =
      (RB.dropLast.reverse).flatten.length := by
    rw [blocksOff, show k - 1 = RB.dropLast.reverse.length by
      rw [List.length_reverse, hRBdrop_len],
      List.take_append_of_le_length (le_refl _), List.take_length, ← List.length_flatten]
  rw [hBo, hDoff, ← hRo, hBdrop_len, hRBdrop_len]
  symm
  apply blocksOff_congr (m := k - 1)
  · omega
  · omega
  intro i hi
  have hiB : i < B.dropLast.length := by omega
  have hiR : i < RB.dropLast.length := by omega
  rw [getD_dropLast B hiB [], getD_dropLast RB hiR []]
  exact hlen i (by omega)

private lemma blocksOff_mono (B : List (List ℕ)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ B.length) :
    blocksOff B i ≤ blocksOff B j := by
  induction j with
  | zero =>
      have hi0 : i = 0 := by omega
      rw [hi0]
  | succ j ih =>
      rcases Nat.lt_or_eq_of_le hij with hlt | hEq
      · have hltj : j < B.length := by omega
        calc blocksOff B i ≤ blocksOff B j := ih (by omega) (by omega)
          _ ≤ blocksOff B j + (B.getD j []).length := Nat.le_add_right _ _
          _ = blocksOff B (j + 1) := by rw [blocksOff_succ_eq B hltj]
      · rw [hEq]

private lemma blocksStart_mono (B : List (List ℕ)) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ B.length) :
    blocksStart B i ≤ blocksStart B j := by
  unfold blocksStart
  have := blocksOff_mono B hij hj
  omega

private lemma blocksStart_succ_eq (B : List (List ℕ)) {j : ℕ} (hj : j < B.length) :
    blocksStart B (j + 1) = blocksStart B j + (B.getD j []).length := by
  unfold blocksStart
  rw [← blocksOff_succ_eq B hj]
  omega

open Classical

private noncomputable def blockIndex (B : List (List ℕ)) (s : ℕ) : ℕ :=
  if h : ∃ j, s < blocksStart B (j + 1) then Nat.find h else 0

private lemma blockIndex_eq_of_mem (B : List (List ℕ)) {s j : ℕ}
    (hj : j < B.length) (h1 : blocksStart B j ≤ s) (h2 : s < blocksStart B (j + 1)) :
    blockIndex B s = j := by
  have hex : ∃ i, s < blocksStart B (i + 1) := ⟨j, h2⟩
  have hfind : blockIndex B s = Nat.find hex := by simp [blockIndex, hex]
  rw [hfind]
  apply le_antisymm
  · exact Nat.find_min' hex h2
  · by_contra hnot
    have hlt : Nat.find hex < j := by omega
    have hspec := Nat.find_spec hex
    have hle : blocksStart B (Nat.find hex + 1) ≤ blocksStart B j :=
      blocksStart_mono B (by omega) (by omega)
    omega

private lemma blockIndex_le_of_lt (B : List (List ℕ)) {s j : ℕ}
    (h : s < blocksStart B (j + 1)) : blockIndex B s ≤ j := by
  have hex : ∃ i, s < blocksStart B (i + 1) := ⟨j, h⟩
  have hfind : blockIndex B s = Nat.find hex := by simp [blockIndex, hex]
  rw [hfind]
  exact Nat.find_min' hex h

private lemma blockIndex_spec (B : List (List ℕ)) {s : ℕ} (hs1 : 1 ≤ s)
    (hsn : s < 1 + B.flatten.length) :
    blockIndex B s < B.length ∧ blocksStart B (blockIndex B s) ≤ s ∧
      s < blocksStart B (blockIndex B s + 1) := by
  have hBpos : 0 < B.length := by
    cases B with
    | nil => simp at hsn; omega
    | cons _ _ => simp
  have hstart_k : blocksStart B B.length = 1 + B.flatten.length := by
    unfold blocksStart
    rw [blocksOff_full]
  have hex : ∃ j, s < blocksStart B (j + 1) := ⟨B.length - 1, by
    rw [Nat.sub_add_cancel hBpos, hstart_k]; omega⟩
  have hfind : blockIndex B s = Nat.find hex := by simp [blockIndex, hex]
  rw [hfind]
  have hfind_lt : Nat.find hex < B.length := by
    have hle := Nat.find_min' hex (show s < blocksStart B ((B.length - 1) + 1) from by
      rw [Nat.sub_add_cancel hBpos, hstart_k]; omega)
    omega
  refine ⟨hfind_lt, ?_, Nat.find_spec hex⟩
  by_cases h0 : Nat.find hex = 0
  · rw [h0]
    unfold blocksStart
    simp only [blocksOff, List.take_zero, List.map_nil, List.sum_nil]
    omega
  · have hpos : 0 < Nat.find hex := Nat.pos_of_ne_zero h0
    have hmin := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    have heq : Nat.find hex - 1 + 1 = Nat.find hex := by omega
    rw [heq] at hmin
    omega

private lemma wordResidual_root_blocks (B : List (List ℕ))
    (hB : ∀ l ∈ B, IsExcList l) {s : ℕ} (hs1 : 1 ≤ s)
    (hsn : s < 1 + B.flatten.length) :
    wordResidual (listWord (B.length :: B.flatten)) 0 s =
      B.length - 1 - blockIndex B s := by
  let w := listWord (B.length :: B.flatten)
  let j := blockIndex B s
  have hjlt : j < B.length := (blockIndex_spec B hs1 hsn).1
  have hstart_le : blocksStart B j ≤ s := (blockIndex_spec B hs1 hsn).2.1
  have hs_lt : s < blocksStart B (j + 1) := (blockIndex_spec B hs1 hsn).2.2
  have hstart_le' : 1 ≤ blocksStart B j := by unfold blocksStart; omega
  have hinf_eq : wordInf w 1 s = (B.length : ℤ) - 1 - j := by
    apply le_antisymm
    · have hle : wordInf w 1 s ≤ wordWalk w (blocksStart B j) :=
        wordInf_le_of_mem hstart_le' hstart_le
      have hW : wordWalk w (blocksStart B j) = (B.length : ℤ) - 1 - j := by
        dsimp [w]
        have hx : 0 ≤ (B.getD j []).length := Nat.zero_le _
        have h := wordWalk_cons_flatten_block B hB hjlt (x := 0) hx
        rw [wordWalk_zero'] at h
        unfold blocksStart
        simpa using h
      rw [hW] at hle
      exact hle
    · apply le_wordInf
      intro t ht
      have ht_bounds : 1 ≤ t ∧ t ≤ s := by
        rcases Finset.mem_insert.mp ht with hts | htI
        · rw [hts]; exact ⟨hs1, le_refl s⟩
        · exact Finset.mem_Icc.mp htI
      have ht_s : t < 1 + B.flatten.length := by omega
      let r := blockIndex B t
      have hrlt : r < B.length := (blockIndex_spec B ht_bounds.1 ht_s).1
      have hrstart : blocksStart B r ≤ t := (blockIndex_spec B ht_bounds.1 ht_s).2.1
      have hrt_lt : t < blocksStart B (r + 1) := (blockIndex_spec B ht_bounds.1 ht_s).2.2
      have hr_le_j : r ≤ j :=
        blockIndex_le_of_lt B (lt_of_le_of_lt ht_bounds.2 hs_lt)
      have hm_r : 1 ≤ (B.getD r []).length :=
        IsExcList.length_pos (hB _ (getD_mem_of_lt hrlt []))
      have hxlt : t - blocksStart B r < (B.getD r []).length := by
        have hsucc := blocksStart_succ_eq B hrlt
        omega
      have hW : wordWalk w t =
          ((B.length : ℤ) - 1 - r) + wordWalk (listWord (B.getD r [])) (t - blocksStart B r) := by
        dsimp [w]
        have ht_eq : t = 1 + blocksOff B r + (t - blocksStart B r) := by
          dsimp [blocksStart] at hrstart ⊢
          omega
        conv_lhs => rw [ht_eq]
        exact wordWalk_cons_flatten_block B hB hrlt (x := t - blocksStart B r) (le_of_lt hxlt)
      have hnonneg : 0 ≤ wordWalk (listWord (B.getD r [])) (t - blocksStart B r) :=
        (hB _ (getD_mem_of_lt hrlt [])).2.2 _ hxlt
      rw [hW]
      omega
  dsimp [j] at hinf_eq
  rw [wordResidual, ite_eq_left (by omega : 0 < s), hinf_eq, wordWalk_zero']
  have hcast : (B.length : ℤ) - 1 - blockIndex B s =
      ((B.length - 1 - blockIndex B s : ℕ) : ℤ) := by
    have := (blockIndex_spec B hs1 hsn).1
    omega
  rw [hcast, sub_zero, Int.toNat_natCast]

private lemma reflected_q_mem (B RB : List (List ℕ)) {k j : ℕ}
    (hBlen : B.length = k) (hRBlen : RB.length = k)
    (hlen : ∀ i < k, (B.getD i []).length = (RB.getD i []).length)
    (hj : j < k - 1) {s : ℕ}
    (hs1 : blocksStart B j ≤ s) (hs2 : s < blocksStart B (j + 1)) :
    let D := RB.dropLast.reverse ++ [[0]]
    blocksStart D (k - 2 - j) ≤ blocksStart B (k - 1) - s ∧
      blocksStart B (k - 1) - s < blocksStart D (k - 2 - j + 1) := by
  intro D
  let idx := k - 2 - j
  have hsum : blocksOff B (j + 1) + blocksOff D idx = blocksOff B (k - 1) :=
    blocksOff_reflect_sum B RB hBlen hRBlen hlen hj
  have hjB : j < B.length := by omega
  have hsucc := blocksOff_succ_eq B hjB
  have hmj : (B.getD j []).length = (D.getD idx []).length := by
    rw [show D.getD idx [] = RB.getD j [] from by
      dsimp [D, idx]
      exact getD_dropLast_reverse RB hRBlen hj]
    exact hlen j (by omega)
  have hstart_rel : blocksStart B (k - 1) = blocksStart B j + (B.getD j []).length +
      blocksOff D idx := by
    unfold blocksStart
    omega
  have hstartD : blocksStart D idx = 1 + blocksOff D idx := rfl
  have hsuccD : blocksStart D (idx + 1) = blocksStart D idx + (D.getD idx []).length :=
    blocksStart_succ_eq D (by
      dsimp [D, idx]
      simp only [List.length_append, List.length_reverse, List.length_dropLast,
        List.length_singleton, hRBlen]
      omega)
  have hsuccB : blocksStart B (j + 1) = blocksStart B j + (B.getD j []).length :=
    blocksStart_succ_eq B hjB
  constructor
  · rw [hstartD, hstart_rel]
    omega
  · rw [hsuccD, hstartD, hstart_rel, hmj]
    omega

private lemma root_residual_reflect_zero (B RB : List (List ℕ)) {k : ℕ}
    (hBlen : B.length = k) (hRBlen : RB.length = k) (hk : 1 ≤ k)
    (hlen : ∀ i < k, (B.getD i []).length = (RB.getD i []).length)
    (hD : ∀ l ∈ (RB.dropLast.reverse ++ [[0]]), IsExcList l) :
    let D := RB.dropLast.reverse ++ [[0]]
    wordResidual (listWord (D.length :: D.flatten)) 0 (blocksStart B (k - 1)) = 0 := by
  intro D
  have hDlen : D.length = k := by
    dsimp [D]
    simp only [List.length_append, List.length_reverse, List.length_dropLast,
      List.length_singleton, hRBlen]
    omega
  have hgetDlast : D.getD (k - 1) [] = [0] := by
    dsimp [D]
    rw [show k - 1 = (RB.dropLast.reverse).length + 0 by
      simp only [List.length_reverse, List.length_dropLast, hRBlen]; omega]
    rw [getD_append_right (l₁ := RB.dropLast.reverse) (l₂ := [[0]]) 0]
    simp
  have hstartD : blocksStart D (k - 1) = blocksStart B (k - 1) := by
    unfold blocksStart
    rw [blocksOff_D_prefix B RB hBlen hRBlen hk hlen]
  have hq1 : 1 ≤ blocksStart B (k - 1) := by unfold blocksStart; omega
  have hq_lt : blocksStart B (k - 1) < 1 + D.flatten.length := by
    have hstartk : blocksStart D k = 1 + D.flatten.length := by
      unfold blocksStart
      rw [← hDlen, blocksOff_full]
    have hsucc := blocksStart_succ_eq D (by omega : k - 1 < D.length)
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1, hgetDlast, hstartD] at hsucc
    simp only [List.length_cons, List.length_nil] at hsucc
    omega
  have hres := wordResidual_root_blocks D hD hq1 hq_lt
  have hidx : blockIndex D (blocksStart B (k - 1)) = k - 1 := by
    apply blockIndex_eq_of_mem D (j := k - 1)
    · rw [hDlen]; omega
    · rw [hstartD]
    · rw [← hstartD]
      have hstartk : blocksStart D k = 1 + D.flatten.length := by
        unfold blocksStart
        rw [← hDlen, blocksOff_full]
      have hk1 : k - 1 + 1 = k := by omega
      rw [hk1, hstartk]
      omega
  rw [hres, hidx, hDlen]
  omega

private lemma root_residual_reflect_pos (B RB : List (List ℕ)) {k : ℕ}
    (hBlen : B.length = k) (hRBlen : RB.length = k) (hk : 1 ≤ k)
    (hlen : ∀ i < k, (B.getD i []).length = (RB.getD i []).length)
    (hD : ∀ l ∈ (RB.dropLast.reverse ++ [[0]]), IsExcList l)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s < 1 + B.flatten.length) :
    let D := RB.dropLast.reverse ++ [[0]]
    wordResidual (listWord (D.length :: D.flatten)) 0 (blocksStart B (k - 1) - s) =
      if blocksStart B (k - 1) ≤ s then 0 else k - (k - 1 - blockIndex B s) := by
  intro D
  have hDlen : D.length = k := by
    dsimp [D]
    simp only [List.length_append, List.length_reverse, List.length_dropLast,
      List.length_singleton, hRBlen]
    omega
  by_cases hlast : blocksStart B (k - 1) ≤ s
  · have hq0 : blocksStart B (k - 1) - s = 0 := Nat.sub_eq_zero_of_le hlast
    rw [hq0, ite_eq_left hlast, wordResidual, ite_eq_right (by omega : ¬ 0 < 0)]
  · have hslt : s < blocksStart B (k - 1) := by omega
    rw [ite_eq_right hlast]
    have hsn' : s < 1 + B.flatten.length := hsn
    let j := blockIndex B s
    have hjlt : j < B.length := (blockIndex_spec B hs1 hsn').1
    have hstart_le : blocksStart B j ≤ s := (blockIndex_spec B hs1 hsn').2.1
    have hs_lt : s < blocksStart B (j + 1) := (blockIndex_spec B hs1 hsn').2.2
    have hj_lt_k1 : j < k - 1 := by
      by_contra hnot
      have hle : k - 1 ≤ j := by omega
      have hmono := blocksStart_mono B hle (by omega : j ≤ B.length)
      omega
    let idx := k - 2 - j
    have hq_start : blocksStart D idx ≤ blocksStart B (k - 1) - s :=
      (reflected_q_mem B RB hBlen hRBlen hlen hj_lt_k1 hstart_le hs_lt).1
    have hq_lt_end : blocksStart B (k - 1) - s < blocksStart D (idx + 1) :=
      (reflected_q_mem B RB hBlen hRBlen hlen hj_lt_k1 hstart_le hs_lt).2
    have hDstart : blocksStart D (idx + 1) = blocksStart D idx + (D.getD idx []).length :=
      blocksStart_succ_eq D (by
        dsimp [D, idx]
        simp only [List.length_append, List.length_reverse, List.length_dropLast,
          List.length_singleton, hRBlen]
        omega)
    have hq1 : 1 ≤ blocksStart B (k - 1) - s := by
      have hDpos : 1 ≤ blocksStart D idx := by unfold blocksStart; omega
      omega
    have hq_lt_after : blocksStart B (k - 1) - s < 1 + D.flatten.length := by
      have hstartk : blocksStart D k = 1 + D.flatten.length := by
        unfold blocksStart
        rw [← hDlen, blocksOff_full]
      have hmono := blocksStart_mono D (by omega : idx + 1 ≤ k) (by omega)
      omega
    have hres := wordResidual_root_blocks D hD hq1 hq_lt_after
    have hidx : blockIndex D (blocksStart B (k - 1) - s) = idx :=
      blockIndex_eq_of_mem D (j := idx)
        (by
          dsimp [D, idx]
          simp only [List.length_append, List.length_reverse, List.length_dropLast,
            List.length_singleton, hRBlen]
          omega)
        hq_start hq_lt_end
    rw [hres, hidx, hDlen]
    have hj_arith : k - 1 - idx = j + 1 := by dsimp [idx]; omega
    have hp_arith : k - (k - 1 - j) = j + 1 := by omega
    rw [show k - 1 - idx = j + 1 from hj_arith, hp_arith]


private lemma isExcList_zero : IsExcList [0] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i hi
  have hi0 : i = 0 := by simpa using hi
  subst i
  simp [wordWalk]

private lemma wordResidual_singleton_zero (b : ℕ) :
    wordResidual (listWord [0]) 0 b = 0 := by
  by_cases hb : 0 < b
  · rw [wordResidual, ite_eq_left hb]
    apply Int.toNat_of_nonpos
    have hW0 : wordWalk (listWord [0]) 0 = 0 := wordWalk_zero' _
    have hinf : wordInf (listWord [0]) (0 + 1) b ≤ wordWalk (listWord [0]) 1 :=
      wordInf_le_of_mem (by omega) (by omega)
    have hW1 : wordWalk (listWord [0]) 1 = -1 := by
      simp [wordWalk, listWord]
    omega
  · rw [wordResidual, ite_eq_right hb]

private lemma wordCost_singleton_zero (q : ℕ → ℝ → ℝ) (x y : ℕ) :
    wordCost q [0] x y = q 0 0 := by
  unfold wordCost
  simp [residualGap, wordResidual_singleton_zero]

private lemma CactusList.valid_mem {cs : CactusList} (h : CactusList.Valid cs) {c : Cactus}
    (hc : c ∈ cs.toList) : Cactus.Valid c := by
  refine (CactusList.ind
    (motive := fun cs => CactusList.Valid cs → ∀ c ∈ cs.toList, Cactus.Valid c) ?_ ?_ cs) h c hc
  · intro hv c hc
    simp [CactusList.toList] at hc
  · intro x xs ih hv c hc
    rcases hv with ⟨hx, hxs⟩
    simp only [CactusList.toList, List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hx
    · exact ih hxs c hc

private lemma sum_range_reflect' {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ i ∈ Finset.range n, f (n - 1 - i)) = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
      change (∑ i ∈ Finset.range (n + 1), f (n - i)) = ∑ i ∈ Finset.range (n + 1), f i
      rw [sum_range_succ_shift (fun i => f (n - i))]
      have hshift : (∑ i ∈ Finset.range n, f (n - (i + 1))) =
          ∑ i ∈ Finset.range n, f (n - 1 - i) := by
        apply Finset.sum_congr rfl
        intro i hi
        have : i < n := Finset.mem_range.mp hi
        congr 1
        omega
      rw [Nat.sub_zero, hshift, ih, Finset.sum_range_succ, add_comm]

private lemma Cactus.word_cons_blocks (k : ℕ) (cs : CactusList) (rest : Cactus)
    (hlen : cs.clen + 1 = k) :
    Cactus.word (Cactus.cons k cs rest) =
      (cs.toList.map Cactus.word ++ [Cactus.word rest]).length ::
        (cs.toList.map Cactus.word ++ [Cactus.word rest]).flatten := by
  have hlenB : (cs.toList.map Cactus.word ++ [Cactus.word rest]).length = k := by
    simp [CactusList.clen_toList, hlen]
  rw [hlenB]
  simp [Cactus.word, CactusList.words_eq_flatten, List.flatten_append]

private lemma Cactus.word_dropLast_append_zero (c : Cactus) :
    (Cactus.word c).dropLast ++ [0] = Cactus.word c := by
  rcases Cactus.word_ends_zero c with ⟨l, hl⟩
  rw [hl, List.dropLast_concat]

private lemma CactusList.words_append (a b : CactusList) :
    CactusList.words (CactusList.append a b) =
      CactusList.words a ++ CactusList.words b := by
  refine CactusList.ind
    (motive := fun a => CactusList.words (CactusList.append a b) =
      CactusList.words a ++ CactusList.words b) ?_ ?_ a
  · simp [CactusList.append, CactusList.words]
  · intro c cs ih
    simp [CactusList.append, CactusList.words, ih, List.append_assoc]

private lemma Cactus.word_mirror_perm (c : Cactus) :
    (Cactus.word (Cactus.mirror c)).Perm (Cactus.word c) := by
  refine (Cactus.mutual_induction
    (motiveC := fun c => (Cactus.word (Cactus.mirror c)).Perm (Cactus.word c))
    (motiveL := fun cs => (CactusList.words (CactusList.mirrorAux cs CactusList.nil)).Perm
      (CactusList.words cs)) ?_ ?_ ?_ ?_).1 c
  · simp [Cactus.mirror, Cactus.word]
  · intro k cs rest hcs hrest
    rw [Cactus.word_mirror_cons, Cactus.word]
    set A := (Cactus.word (Cactus.mirror rest)).dropLast
    set M := CactusList.words (CactusList.mirrorAux cs CactusList.nil)
    have hRlast : A ++ [0] = Cactus.word (Cactus.mirror rest) :=
      Cactus.word_dropLast_append_zero _
    have hRmid : ((cs.toList.map (fun c => Cactus.word (Cactus.mirror c))).reverse).flatten = M :=
      (CactusList.words_mirrorAux cs).symm
    rw [hRmid]
    have h1 : (A ++ k :: (M ++ [0])).Perm (k :: (M ++ (A ++ [0]))) := by
      have hpm : (A ++ k :: (M ++ [0])).Perm (k :: (A ++ (M ++ [0]))) := List.perm_middle
      have hcomm : (A ++ (M ++ [0])).Perm (M ++ (A ++ [0])) :=
        List.perm_append_comm_assoc A M [0]
      exact hpm.trans (List.Perm.cons k hcomm)
    have h2 : (k :: (M ++ (A ++ [0]))).Perm (k :: (CactusList.words cs ++ Cactus.word rest)) := by
      rw [hRlast]
      exact List.Perm.cons k (hcs.append hrest)
    exact h1.trans h2
  · simp [CactusList.mirrorAux, CactusList.words]
  · intro c cs hc hcs
    have h1 : CactusList.mirrorAux (CactusList.cons c cs) CactusList.nil =
        CactusList.append (CactusList.mirrorAux cs CactusList.nil)
          (CactusList.cons (Cactus.mirror c) CactusList.nil) := by
      rw [show CactusList.mirrorAux (CactusList.cons c cs) CactusList.nil =
          CactusList.mirrorAux cs (CactusList.cons (Cactus.mirror c) CactusList.nil) from rfl,
        CactusList.mirrorAux_eq_append]
    rw [h1, CactusList.words_append]
    simp only [CactusList.words, List.append_nil]
    exact (hcs.append hc).trans List.perm_append_comm

private lemma isTreeExcursion_of_excursionWord {n : ℕ} {k : ℕ → ℕ}
    (hk : IsExcursionWord n k) :
    BGW.IsTreeExcursion (List.ofFn fun j : Fin n => (k j : ℤ) - 1) := by
  let xs := List.ofFn fun j : Fin n => (k j : ℤ) - 1
  have htake : ∀ i ≤ n, (xs.take i).sum = wordWalk k i := by
    intro i hin
    induction i with
    | zero => simp [wordWalk]
    | succ i ih =>
        have hi_lt : i < n := by omega
        have hlen : i < xs.length := by simp [xs, hi_lt]
        rw [List.take_succ_eq_append_getElem hlen, List.sum_append, List.sum_singleton,
          ih (by omega), wordWalk_succ']
        simp [xs, List.getElem_ofFn]
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    have : (0 : ℤ) ≤ (k j : ℤ) := Nat.cast_nonneg _
    omega
  · have hsum : xs.sum = ∑ j ∈ Finset.range n, ((k j : ℤ) - 1) := by
      dsimp only [xs]
      rw [List.sum_ofFn]
      simpa using (Fin.sum_univ_eq_sum_range (fun j => ((k j : ℤ) - 1)) n)
    rw [hsum]
    exact hk.2.2
  · intro i hi
    rw [List.length_ofFn] at hi
    rw [htake i (le_of_lt hi)]
    exact hk.2.1 i hi

private lemma degrees_of_excursionWord_decode {n : ℕ} {k : ℕ → ℕ}
    {t : BGW.PlaneTree}
    (ht : t.increments = List.ofFn fun j : Fin n => (k j : ℤ) - 1) :
    t.degrees = List.ofFn fun j : Fin n => k j := by
  let f : ℕ → ℤ := fun d => (d : ℤ) - 1
  let ys := List.ofFn fun j : Fin n => k j
  let xs := List.ofFn fun j : Fin n => (k j : ℤ) - 1
  have hinj : Function.Injective f := by
    intro a b h
    dsimp [f] at h
    have h' : (a : ℤ) = (b : ℤ) := by omega
    exact_mod_cast h'
  have hys : ys.map f = xs := by
    dsimp [ys, xs, f]
    rw [List.map_ofFn]
    rfl
  have hdeg_inc : t.degrees.map f = t.increments := rfl
  have hmap : ys.map f = t.degrees.map f := by
    rw [hys]
    dsimp only [xs]
    rw [← ht]
    exact hdeg_inc.symm
  have hmap' := (List.map_injective_iff.mpr hinj) hmap
  simpa [ys] using hmap'.symm

private lemma exists_tree_of_excursionWord {n : ℕ} {k : ℕ → ℕ}
    (hk : IsExcursionWord n k) :
    ∃ t : BGW.PlaneTree, t.degrees = List.ofFn (fun j : Fin n => k j) ∧
      BGW.PlaneForest.ofDegrees? (List.ofFn (fun j : Fin n => k j)) = some [t] := by
  let xs := List.ofFn fun j : Fin n => (k j : ℤ) - 1
  have hxs : BGW.IsTreeExcursion xs := isTreeExcursion_of_excursionWord hk
  obtain ⟨t, ht, _⟩ := (BGW.PlaneTree.isTreeExcursion_iff_existsUnique xs).mp hxs
  have hdeg := degrees_of_excursionWord_decode ht
  refine ⟨t, hdeg, ?_⟩
  rw [BGW.PlaneForest.ofDegrees?_eq_some_iff]
  simpa [BGW.PlaneForest.degrees] using hdeg

private lemma exists_fin_perm_of_perm {α : Type*} (d : α) {l₁ l₂ : List α}
    (h : l₁.Perm l₂) :
    ∃ σ : Equiv.Perm (Fin l₁.length), ∀ i : Fin l₁.length,
      l₂.getD i.1 d = l₁.getD (σ i).1 d := by
  refine List.Perm.rec
    (motive := fun {l₁ l₂} _ => ∃ σ : Equiv.Perm (Fin l₁.length), ∀ i : Fin l₁.length,
      l₂.getD i.1 d = l₁.getD (σ i).1 d) ?_ ?_ ?_ ?_ h
  · exact ⟨Equiv.refl _, fun i => by simp⟩
  · intro x l₁ l₂ h ih
    obtain ⟨τ, hτ⟩ := ih
    let σ : Equiv.Perm (Fin (x :: l₁).length) :=
      (finSuccEquiv l₁.length).trans ((Equiv.optionCongr τ).trans (finSuccEquiv l₁.length).symm)
    refine ⟨σ, ?_⟩
    intro i
    cases hfi : finSuccEquiv l₁.length i with
    | none =>
        have hi0 : i = 0 := (finSuccEquiv_eq_none).mp hfi
        subst i
        have hσ0 : (σ 0).1 = 0 := by simp [σ, finSuccEquiv_zero]
        rw [hσ0]
        simp
    | some j =>
        have hi : i = j.succ := (finSuccEquiv_eq_some).mp hfi
        subst i
        have hσj : (σ j.succ).1 = (τ j).1 + 1 := by simp [σ, finSuccEquiv_succ]
        rw [hσj]
        simp only [List.getD_cons_succ]
        exact hτ j
  · intro x y l
    let σ : Equiv.Perm (Fin (y :: x :: l).length) :=
      Equiv.swap ⟨0, by simp⟩ ⟨1, by simp⟩
    refine ⟨σ, ?_⟩
    intro i
    by_cases h0 : i.1 = 0
    · have hi : i = ⟨0, by simp⟩ := Fin.ext h0
      subst i
      have hσ : (σ ⟨0, by simp⟩).1 = 1 := by simp [σ, Equiv.swap_apply_left]
      rw [hσ]
      simp
    · by_cases h1 : i.1 = 1
      · have hi : i = ⟨1, by simp⟩ := Fin.ext h1
        subst i
        have hσ : (σ ⟨1, by simp⟩).1 = 0 := by simp [σ, Equiv.swap_apply_right]
        rw [hσ]
        simp
      · have hσ : σ i = i := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro h; exact h0 (by simpa using congrArg Fin.val h)
          · intro h; exact h1 (by simpa using congrArg Fin.val h)
        rw [hσ]
        obtain ⟨k, hk⟩ : ∃ k, i.1 = k + 2 := ⟨i.1 - 2, by omega⟩
        have hget2 : (x :: y :: l).getD i.1 d = l.getD k d := by
          rw [hk]; simp
        have hget1 : (y :: x :: l).getD i.1 d = l.getD k d := by
          rw [hk]; simp
        rw [hget2, hget1]
  · intro l₁ l₂ l₃ h1 h2 ih1 ih2
    obtain ⟨σ₁, hσ₁⟩ := ih1
    obtain ⟨σ₂, hσ₂⟩ := ih2
    have hlen : l₂.length = l₁.length := h1.length_eq.symm
    let f : Fin l₁.length → Fin l₁.length := fun i =>
      σ₁ (Fin.cast hlen (σ₂ (Fin.cast hlen.symm i)))
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h1' := σ₁.injective hij
      have hval : (Fin.cast hlen (σ₂ (Fin.cast hlen.symm i))).1 =
          (Fin.cast hlen (σ₂ (Fin.cast hlen.symm j))).1 := congrArg Fin.val h1'
      simp only [Fin.val_cast] at hval
      have h2' : σ₂ (Fin.cast hlen.symm i) = σ₂ (Fin.cast hlen.symm j) := Fin.ext hval
      have h3' := σ₂.injective h2'
      have h4' := congrArg Fin.val h3'
      simp only [Fin.val_cast] at h4'
      exact Fin.ext h4'
    let σ : Equiv.Perm (Fin l₁.length) :=
      Equiv.ofBijective f ⟨hf_inj, Finite.injective_iff_surjective.mp hf_inj⟩
    refine ⟨σ, ?_⟩
    intro i
    have hσval : (σ i).1 = (σ₁ (Fin.cast hlen (σ₂ (Fin.cast hlen.symm i)))).1 := rfl
    rw [hσval]
    have hstep2 := hσ₂ (Fin.cast hlen.symm i)
    simp only [Fin.val_cast] at hstep2
    rw [hstep2]
    have hstep1 := hσ₁ (Fin.cast hlen (σ₂ (Fin.cast hlen.symm i)))
    simp only [Fin.val_cast] at hstep1
    exact hstep1


private lemma list_blocks_length_eq (cs : CactusList) (rest : Cactus) {i : ℕ}
    (hi : i < (cs.toList.map Cactus.word ++ [Cactus.word rest]).length) :
    ((cs.toList.map Cactus.word ++ [Cactus.word rest]).getD i []).length =
      ((cs.toList.map (fun c => Cactus.word (Cactus.mirror c)) ++
        [Cactus.word (Cactus.mirror rest)]).getD i []).length := by
  simp only [List.length_append, List.length_map, List.length_singleton] at hi
  by_cases hlt : i < cs.toList.length
  · rw [getD_append_left (l₁ := cs.toList.map Cactus.word)
        (l₂ := [Cactus.word rest]) (by simpa using hlt)]
    rw [getD_append_left
        (l₁ := cs.toList.map (fun c => Cactus.word (Cactus.mirror c)))
        (l₂ := [Cactus.word (Cactus.mirror rest)]) (by simpa using hlt)]
    rw [List.getD_eq_getElem (l := cs.toList.map Cactus.word) (d := [])
        (by simpa using hlt),
      List.getD_eq_getElem
        (l := cs.toList.map (fun c => Cactus.word (Cactus.mirror c))) (d := [])
        (by simpa using hlt)]
    simp [Cactus.word_mirror_length]
  · have hi_eq : i = cs.toList.length := by omega
    subst i
    have h1 : (cs.toList.map Cactus.word ++ [Cactus.word rest]).getD cs.toList.length [] =
        [Cactus.word rest].getD 0 [] := by
      simp
    have h2 : (cs.toList.map (fun c => Cactus.word (Cactus.mirror c)) ++
          [Cactus.word (Cactus.mirror rest)]).getD cs.toList.length [] =
        [Cactus.word (Cactus.mirror rest)].getD 0 [] := by
      simp
    rw [h1, h2]
    simp [Cactus.word_mirror_length]

private lemma blocks_off_last_add (B : List (List ℕ)) {k : ℕ} (hBlen : B.length = k)
    (hk : 1 ≤ k) :
    blocksOff B (k - 1) + (B.getD (k - 1) []).length = B.flatten.length := by
  have h := blocksOff_succ_eq B (j := k - 1) (by omega : k - 1 < B.length)
  have hk1 : k - 1 + 1 = k := by omega
  calc blocksOff B (k - 1) + (B.getD (k - 1) []).length
      = blocksOff B k := by rw [← hk1]; exact h
    _ = blocksOff B B.length := by rw [hBlen]
    _ = B.flatten.length := blocksOff_full B

private lemma reflect_rest_clamp (B : List (List ℕ)) {k s : ℕ}
    (hBlen : B.length = k) (hk : 1 ≤ k)
    (hLpos : 1 ≤ (B.getD (k - 1) []).length)
    (hs : s < 1 + B.flatten.length) :
    min (1 + B.flatten.length - 1 - s) ((B.getD (k - 1) []).length - 1) =
      (B.getD (k - 1) []).length - 1 - blocksClamp B (k - 1) s := by
  have hoff := blocks_off_last_add B hBlen hk
  have hclamp : blocksClamp B (k - 1) s =
      min (s - (1 + blocksOff B (k - 1))) ((B.getD (k - 1) []).length - 1) := rfl
  rw [hclamp]
  by_cases hcase : s ≤ blocksOff B (k - 1)
  · have hsub : s - (1 + blocksOff B (k - 1)) = 0 := Nat.sub_eq_zero_of_le (by omega)
    rw [hsub, Nat.zero_min, Nat.sub_zero]
    have hge : (B.getD (k - 1) []).length - 1 ≤ 1 + B.flatten.length - 1 - s := by omega
    exact min_eq_right hge
  · have hd_le : s - (1 + blocksOff B (k - 1)) ≤ (B.getD (k - 1) []).length - 1 := by omega
    rw [min_eq_left hd_le]
    have harg : 1 + B.flatten.length - 1 - s =
        (B.getD (k - 1) []).length - 1 - (s - (1 + blocksOff B (k - 1))) := by omega
    rw [harg]
    exact min_eq_left (by omega)

private lemma reflect_after_index (B : List (List ℕ)) {k s : ℕ}
    (hBlen : B.length = k) (hk : 1 ≤ k)
    (hLpos : 1 ≤ (B.getD (k - 1) []).length)
    (_hs : s < 1 + B.flatten.length) :
    1 + B.flatten.length - 1 - s - ((B.getD (k - 1) []).length - 1) =
      blocksStart B (k - 1) - s := by
  have hoff := blocks_off_last_add B hBlen hk
  unfold blocksStart
  omega

private lemma root_residual_le (B : List (List ℕ)) {k : ℕ}
    (hBlen : B.length = k) (hB : ∀ l ∈ B, IsExcList l) {s : ℕ}
    (hs : s < 1 + B.flatten.length) :
    wordResidual (listWord (B.length :: B.flatten)) 0 s ≤ k := by
  by_cases hs0 : s = 0
  · subst s
    unfold wordResidual
    rw [ite_eq_right (by omega : ¬ 0 < 0)]
    omega
  · have hs1 : 1 ≤ s := by omega
    rw [wordResidual_root_blocks B hB hs1 hs, hBlen]
    omega

private lemma root_residual_reflect (B RB : List (List ℕ)) {k : ℕ}
    (hBlen : B.length = k) (hRBlen : RB.length = k) (hk : 1 ≤ k)
    (hlen : ∀ i < k, (B.getD i []).length = (RB.getD i []).length)
    (hB : ∀ l ∈ B, IsExcList l)
    (hD : ∀ l ∈ (RB.dropLast.reverse ++ [[0]]), IsExcList l)
    {s : ℕ} (hs : s < 1 + B.flatten.length) :
    let D := RB.dropLast.reverse ++ [[0]]
    wordResidual (listWord (D.length :: D.flatten)) 0 (blocksStart B (k - 1) - s) =
      if wordResidual (listWord (B.length :: B.flatten)) 0 s = 0 then 0
      else k - wordResidual (listWord (B.length :: B.flatten)) 0 s := by
  intro D
  by_cases hs0 : s = 0
  · subst s
    rw [Nat.sub_zero]
    rw [root_residual_reflect_zero B RB hBlen hRBlen hk hlen hD]
    have hR0 : wordResidual (listWord (B.length :: B.flatten)) 0 0 = 0 := by
      unfold wordResidual
      rw [ite_eq_right (by omega : ¬ 0 < 0)]
    rw [hR0]
    simp
  · have hs1 : 1 ≤ s := by omega
    rw [root_residual_reflect_pos B RB hBlen hRBlen hk hlen hD hs1 hs]
    rw [wordResidual_root_blocks B hB hs1 hs, hBlen]
    by_cases hstart : blocksStart B (k - 1) ≤ s
    · have hj : blockIndex B s = k - 1 := by
        have hle : blockIndex B s ≤ k - 1 := by
          have hkstart : blocksStart B k = 1 + B.flatten.length := by
            unfold blocksStart
            rw [← hBlen, blocksOff_full]
          apply blockIndex_le_of_lt B (j := k - 1)
          rw [show k - 1 + 1 = k by omega, hkstart]
          exact hs
        by_contra hne
        have hlt : blockIndex B s < k - 1 := by omega
        have hmono := blocksStart_mono B (show blockIndex B s + 1 ≤ k - 1 by omega)
          (by omega : k - 1 ≤ B.length)
        have hspec := (blockIndex_spec B hs1 hs).2.2
        omega
      rw [ite_eq_left hstart, hj]
      have hsub : k - 1 - (k - 1) = 0 := by omega
      rw [hsub]
      simp
    · have hspec := blockIndex_spec B hs1 hs
      have hj : blockIndex B s < k - 1 := by
        by_contra hnot
        have hge : k - 1 ≤ blockIndex B s := by omega
        have hmono := blocksStart_mono B hge (by omega : blockIndex B s ≤ B.length)
        omega
      rw [ite_eq_right hstart]
      have hne : k - 1 - blockIndex B s ≠ 0 := by omega
      rw [ite_eq_right hne]

private lemma q_reflect_gap (q : ℕ → ℝ → ℝ) (hq : ∀ m h, q m (m - h) = q m h)
    {k rS rT lS lT : ℕ} (hrS : rS ≤ k) (hrT : rT ≤ k)
    (hlS : lS = if rS = 0 then 0 else k - rS)
    (hlT : lT = if rT = 0 then 0 else k - rT) :
    q k |(lS : ℝ) - (lT : ℝ)| = q k |(rS : ℝ) - (rT : ℝ)| := by
  by_cases hS : rS = 0 <;> by_cases hT : rT = 0
  · simp [hlS, hlT, hS, hT]
  · rw [hlS, hlT, ite_eq_left hS, ite_eq_right hT, Nat.cast_zero, hS, Nat.cast_zero]
    have h1 : |(0 : ℝ) - ((k - rT : ℕ) : ℝ)| = ((k - rT : ℕ) : ℝ) := by
      rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    have h2 : |(0 : ℝ) - (rT : ℝ)| = (rT : ℝ) := by
      rw [zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [h1, h2, Nat.cast_sub hrT]
    exact hq k rT
  · rw [hlS, hlT, ite_eq_right hS, ite_eq_left hT, Nat.cast_zero, hT, Nat.cast_zero]
    have h1 : |((k - rS : ℕ) : ℝ) - (0 : ℝ)| = ((k - rS : ℕ) : ℝ) := by
      rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    have h2 : |(rS : ℝ) - (0 : ℝ)| = (rS : ℝ) := by
      rw [sub_zero, abs_of_nonneg (Nat.cast_nonneg _)]
    rw [h1, h2, Nat.cast_sub hrS]
    exact hq k rS
  · rw [hlS, hlT, ite_eq_right hS, ite_eq_right hT]
    have hcS : ((k - rS : ℕ) : ℝ) = (k : ℝ) - (rS : ℝ) := Nat.cast_sub hrS
    have hcT : ((k - rT : ℕ) : ℝ) = (k : ℝ) - (rT : ℝ) := Nat.cast_sub hrT
    rw [hcS, hcT]
    have hring : ((k : ℝ) - (rS : ℝ)) - ((k : ℝ) - (rT : ℝ)) = (rT : ℝ) - (rS : ℝ) := by ring
    rw [hring, abs_sub_comm]

private lemma root_term_reflect (q : ℕ → ℝ → ℝ) (hq : ∀ m h, q m (m - h) = q m h)
    (B RB D : List (List ℕ)) {k : ℕ}
    (hDdef : D = RB.dropLast.reverse ++ [[0]])
    (hBlen : B.length = k) (hRBlen : RB.length = k) (hk : 1 ≤ k)
    (hlen : ∀ i < k, (B.getD i []).length = (RB.getD i []).length)
    (hB : ∀ l ∈ B, IsExcList l)
    (hD : ∀ l ∈ D, IsExcList l)
    {s t : ℕ} (hs : s < 1 + B.flatten.length) (ht : t < 1 + B.flatten.length) :
    q k (residualGap (listWord (D.length :: D.flatten))
        (blocksStart B (k - 1) - s) (blocksStart B (k - 1) - t) 0) =
      q k (residualGap (listWord (B.length :: B.flatten)) s t 0) := by
  rw [hDdef] at hD ⊢
  have hresS := root_residual_reflect B RB hBlen hRBlen hk hlen hB hD hs
  have hresT := root_residual_reflect B RB hBlen hRBlen hk hlen hB hD ht
  have hleS := root_residual_le B hBlen hB hs
  have hleT := root_residual_le B hBlen hB ht
  simpa only [residualGap] using q_reflect_gap q hq hleS hleT hresS hresT

private lemma blocks_sum_reflect (q : ℕ → ℝ → ℝ)
    (B RB D : List (List ℕ)) {k : ℕ}
    (hDdef : D = RB.dropLast.reverse ++ [[0]])
    (hBlen : B.length = k) (hRBlen : RB.length = k) (_hk : 1 ≤ k)
    (hlen : ∀ i < k, (B.getD i []).length = (RB.getD i []).length)
    (hBpos : ∀ j < k - 1, 1 ≤ (B.getD j []).length)
    (hblock : ∀ j < k - 1, ∀ u v,
      u < (B.getD j []).length → v < (B.getD j []).length →
      wordCost q (RB.getD j []) ((B.getD j []).length - 1 - u)
          ((B.getD j []).length - 1 - v) =
        wordCost q (B.getD j []) u v)
    {s t : ℕ} (_hs : s < 1 + B.flatten.length) (_ht : t < 1 + B.flatten.length) :
    (∑ i ∈ Finset.range (k - 1),
        wordCost q (D.getD i [])
          (blocksClamp D i (blocksStart B (k - 1) - s))
          (blocksClamp D i (blocksStart B (k - 1) - t))) =
      ∑ j ∈ Finset.range (k - 1),
        wordCost q (B.getD j []) (blocksClamp B j s) (blocksClamp B j t) := by
  subst D
  let f : ℕ → ℝ := fun i =>
    wordCost q ((RB.dropLast.reverse ++ [[0]]).getD i [])
      (blocksClamp (RB.dropLast.reverse ++ [[0]]) i (blocksStart B (k - 1) - s))
      (blocksClamp (RB.dropLast.reverse ++ [[0]]) i (blocksStart B (k - 1) - t))
  rw [← sum_range_reflect' f (k - 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjlt : j < k - 1 := Finset.mem_range.mp hj
  have hidx : k - 1 - 1 - j = k - 2 - j := by omega
  dsimp only [f]
  rw [hidx, getD_dropLast_reverse RB hRBlen hjlt]
  rw [blocksClamp_reflect B RB hBlen hRBlen hlen hjlt (hBpos j hjlt) s,
    blocksClamp_reflect B RB hBlen hRBlen hlen hjlt (hBpos j hjlt) t]
  have hu : blocksClamp B j s < (B.getD j []).length := by
    have hbc : blocksClamp B j s =
        min (s - blocksStart B j) ((B.getD j []).length - 1) := rfl
    rw [hbc]
    have hle := min_le_right (s - blocksStart B j) ((B.getD j []).length - 1)
    have hpos := hBpos j hjlt
    omega
  have hv : blocksClamp B j t < (B.getD j []).length := by
    have hbc : blocksClamp B j t =
        min (t - blocksStart B j) ((B.getD j []).length - 1) := rfl
    rw [hbc]
    have hle := min_le_right (t - blocksStart B j) ((B.getD j []).length - 1)
    have hpos := hBpos j hjlt
    omega
  exact hblock j hjlt _ _ hu hv

private lemma cost_mirror (q : ℕ → ℝ → ℝ) (hq : ∀ m h, q m (m - h) = q m h)
    (c : Cactus) (hc : Cactus.Valid c) :
    ∀ s t, s < (Cactus.word c).length → t < (Cactus.word c).length →
      wordCost q (Cactus.word (Cactus.mirror c)) ((Cactus.word c).length - 1 - s)
        ((Cactus.word c).length - 1 - t) =
      wordCost q (Cactus.word c) s t := by
  let P : Cactus → Prop := fun c => Cactus.Valid c →
    ∀ s t, s < (Cactus.word c).length → t < (Cactus.word c).length →
      wordCost q (Cactus.word (Cactus.mirror c)) ((Cactus.word c).length - 1 - s)
        ((Cactus.word c).length - 1 - t) =
      wordCost q (Cactus.word c) s t
  let PL : CactusList → Prop := fun cs => ∀ c ∈ cs.toList, P c
  have h := (Cactus.mutual_induction (motiveC := P) (motiveL := PL) ?_ ?_ ?_ ?_)
  · exact h.1 c hc
  · intro _ s t _ _
    simp [Cactus.mirror, Cactus.word, wordCost_singleton_zero]
  · intro k cs rest ihcs ihrest hv s t hs ht
    rcases hv with ⟨hk, hclen, hcsValid, hrestValid⟩
    let B : List (List ℕ) := cs.toList.map Cactus.word ++ [Cactus.word rest]
    let RB : List (List ℕ) :=
      cs.toList.map (fun c => Cactus.word (Cactus.mirror c)) ++
        [Cactus.word (Cactus.mirror rest)]
    let D : List (List ℕ) := RB.dropLast.reverse ++ [[0]]
    have hBlen : B.length = k := by
      dsimp [B]
      simp only [List.length_append, List.length_map, List.length_singleton]
      rw [CactusList.clen_toList]
      omega
    have hRBlen : RB.length = k := by
      dsimp [RB]
      simp only [List.length_append, List.length_map, List.length_singleton]
      rw [CactusList.clen_toList]
      omega
    have hlen : ∀ i < k, (B.getD i []).length = (RB.getD i []).length := by
      intro i hi
      have hiB : i < B.length := by omega
      dsimp [B, RB] at hiB ⊢
      exact list_blocks_length_eq cs rest hiB
    have hBexc : ∀ l ∈ B, IsExcList l := by
      intro l hl
      dsimp [B] at hl
      rw [List.mem_append] at hl
      rcases hl with hmap | hlast
      · rw [List.mem_map] at hmap
        obtain ⟨x, hx, rfl⟩ := hmap
        exact Cactus.isExcList_word x (CactusList.valid_mem hcsValid hx)
      · simp only [List.mem_singleton] at hlast
        subst l
        exact Cactus.isExcList_word rest hrestValid
    have hRBexc : ∀ l ∈ RB, IsExcList l := by
      intro l hl
      dsimp [RB] at hl
      rw [List.mem_append] at hl
      rcases hl with hmap | hlast
      · rw [List.mem_map] at hmap
        obtain ⟨x, hx, rfl⟩ := hmap
        exact Cactus.isExcList_word (Cactus.mirror x)
          (Cactus.valid_mirror x (CactusList.valid_mem hcsValid hx))
      · simp only [List.mem_singleton] at hlast
        subst l
        exact Cactus.isExcList_word (Cactus.mirror rest)
          (Cactus.valid_mirror rest hrestValid)
    have hDexc : ∀ l ∈ D, IsExcList l := by
      intro l hl
      dsimp [D] at hl
      rw [List.mem_append] at hl
      rcases hl with hrev | hlast
      · rw [List.mem_reverse] at hrev
        exact hRBexc l (List.mem_of_mem_dropLast hrev)
      · simp only [List.mem_singleton] at hlast
        subst l
        exact isExcList_zero
    have hDlen : D.length = k := by
      dsimp [D]
      simp only [List.length_append, List.length_reverse, List.length_dropLast,
        List.length_singleton, hRBlen]
      omega
    have hBget_last : B.getD (k - 1) [] = Cactus.word rest := by
      dsimp [B]
      have hcsLen : cs.toList.length = cs.clen := CactusList.clen_toList cs
      have hk1 : k - 1 = cs.toList.length := by omega
      rw [hk1]
      simp
    have hLpos : 1 ≤ (B.getD (k - 1) []).length := by
      rw [hBget_last]
      exact List.length_pos_of_ne_nil (Cactus.word_ne_nil rest)
    have hBword : Cactus.word (Cactus.cons k cs rest) = B.length :: B.flatten := by
      dsimp [B]
      exact Cactus.word_cons_blocks k cs rest hclen
    have hnB : (Cactus.word (Cactus.cons k cs rest)).length = 1 + B.flatten.length := by
      rw [hBword]
      simp only [List.length_cons]
      omega
    let R : List ℕ := Cactus.word (Cactus.mirror rest)
    have hRexc : IsExcList R := Cactus.isExcList_word (Cactus.mirror rest)
      (Cactus.valid_mirror rest hrestValid)
    have hRlen : R.length = (B.getD (k - 1) []).length := by
      dsimp [R]
      rw [hBget_last, Cactus.word_mirror_length]
    have hRdrop : R.dropLast.length = (B.getD (k - 1) []).length - 1 := by
      rw [List.length_dropLast, hRlen]
    have hmword : Cactus.word (Cactus.mirror (Cactus.cons k cs rest)) =
        R.dropLast ++ (D.length :: D.flatten) := by
      rw [Cactus.word_mirror_cons, hDlen]
      dsimp [R, D, RB]
      rw [List.dropLast_concat]
      simp
    have hsB : s < 1 + B.flatten.length := by rw [← hnB]; exact hs
    have htB : t < 1 + B.flatten.length := by rw [← hnB]; exact ht
    have hSmin : min ((Cactus.word (Cactus.cons k cs rest)).length - 1 - s)
          R.dropLast.length =
        R.length - 1 - blocksClamp B (k - 1) s := by
      rw [hnB, hRdrop, hRlen]
      exact reflect_rest_clamp B hBlen hk hLpos hsB
    have hTmin : min ((Cactus.word (Cactus.cons k cs rest)).length - 1 - t)
          R.dropLast.length =
        R.length - 1 - blocksClamp B (k - 1) t := by
      rw [hnB, hRdrop, hRlen]
      exact reflect_rest_clamp B hBlen hk hLpos htB
    have hSafter : ((Cactus.word (Cactus.cons k cs rest)).length - 1 - s) -
          R.dropLast.length =
        blocksStart B (k - 1) - s := by
      rw [hnB, hRdrop]
      exact reflect_after_index B hBlen hk hLpos hsB
    have hTafter : ((Cactus.word (Cactus.cons k cs rest)).length - 1 - t) -
          R.dropLast.length =
        blocksStart B (k - 1) - t := by
      rw [hnB, hRdrop]
      exact reflect_after_index B hBlen hk hLpos htB
    have hclamp_lt : ∀ u, u < 1 + B.flatten.length →
        blocksClamp B (k - 1) u < R.length := by
      intro u _hu
      have hbc : blocksClamp B (k - 1) u =
          min (u - blocksStart B (k - 1)) ((B.getD (k - 1) []).length - 1) := rfl
      have hle : blocksClamp B (k - 1) u ≤ (B.getD (k - 1) []).length - 1 := by
        rw [hbc]
        exact min_le_right _ _
      have hpos := hLpos
      omega
    have hrest_eq :
        wordCost q R (R.length - 1 - blocksClamp B (k - 1) s)
          (R.length - 1 - blocksClamp B (k - 1) t) =
          wordCost q (Cactus.word rest) (blocksClamp B (k - 1) s)
            (blocksClamp B (k - 1) t) := by
      have hmR : R.length = (Cactus.word rest).length := Cactus.word_mirror_length rest
      dsimp only [R]
      rw [Cactus.word_mirror_length rest]
      have hu : blocksClamp B (k - 1) s < (Cactus.word rest).length := by
        rw [← hmR]
        exact hclamp_lt s hsB
      have hv : blocksClamp B (k - 1) t < (Cactus.word rest).length := by
        rw [← hmR]
        exact hclamp_lt t htB
      exact ihrest hrestValid _ _ hu hv
    have hafter_eq :
        wordCost q (D.length :: D.flatten)
          (((Cactus.word (Cactus.cons k cs rest)).length - 1 - s) - R.dropLast.length)
          (((Cactus.word (Cactus.cons k cs rest)).length - 1 - t) - R.dropLast.length) =
        q D.length (residualGap (listWord (D.length :: D.flatten))
            (blocksStart B (k - 1) - s) (blocksStart B (k - 1) - t) 0) +
          ∑ i ∈ Finset.range D.length,
            wordCost q (D.getD i [])
              (blocksClamp D i (blocksStart B (k - 1) - s))
              (blocksClamp D i (blocksStart B (k - 1) - t)) := by
      rw [hSafter, hTafter]
      exact cost_decompose D hDexc q _ _
    have hBdecomp :
        wordCost q (Cactus.word (Cactus.cons k cs rest)) s t =
          q B.length (residualGap (listWord (B.length :: B.flatten)) s t 0) +
            ∑ j ∈ Finset.range B.length,
              wordCost q (B.getD j []) (blocksClamp B j s) (blocksClamp B j t) := by
      rw [hBword]
      exact cost_decompose B hBexc q s t
    have hblock : ∀ j < k - 1, ∀ u v,
        u < (B.getD j []).length → v < (B.getD j []).length →
        wordCost q (RB.getD j []) ((B.getD j []).length - 1 - u)
            ((B.getD j []).length - 1 - v) =
          wordCost q (B.getD j []) u v := by
      intro j hj u v hu hv
      have hcsLen : cs.toList.length = cs.clen := CactusList.clen_toList cs
      have hjcs : j < cs.toList.length := by omega
      have hBget : B.getD j [] = Cactus.word (cs.toList[j]'hjcs) := by
        dsimp [B]
        have hlt : j < (cs.toList.map Cactus.word).length := by simpa using hjcs
        rw [getD_append_left (l₁ := cs.toList.map Cactus.word)
          (l₂ := [Cactus.word rest]) hlt]
        rw [List.getD_eq_getElem (l := cs.toList.map Cactus.word) (d := []) hlt]
        simp
      have hRBget : RB.getD j [] =
          Cactus.word (Cactus.mirror (cs.toList[j]'hjcs)) := by
        dsimp [RB]
        have hlt : j < (cs.toList.map (fun c => Cactus.word (Cactus.mirror c))).length := by
          simpa using hjcs
        rw [getD_append_left
          (l₁ := cs.toList.map (fun c => Cactus.word (Cactus.mirror c)))
          (l₂ := [Cactus.word (Cactus.mirror rest)]) hlt]
        rw [List.getD_eq_getElem
          (l := cs.toList.map (fun c => Cactus.word (Cactus.mirror c))) (d := []) hlt]
        simp
      rw [hBget] at hu hv
      rw [hBget, hRBget]
      exact ihcs (cs.toList[j]'hjcs) (List.getElem_mem hjcs)
        (CactusList.valid_mem hcsValid (List.getElem_mem hjcs)) u v hu hv
    have hBpos : ∀ j < k - 1, 1 ≤ (B.getD j []).length := by
      intro j hj
      have hjB : j < B.length := by omega
      exact IsExcList.length_pos (hBexc _ (getD_mem_of_lt hjB []))
    have hsum_reflect := blocks_sum_reflect q B RB D rfl hBlen hRBlen hk hlen
      hBpos hblock hsB htB
    have hroot_reflect := root_term_reflect q hq B RB D rfl hBlen hRBlen hk hlen
      hBexc hDexc hsB htB
    have hroot_reflect' :
        q D.length (residualGap (listWord (D.length :: D.flatten))
            (blocksStart B (k - 1) - s) (blocksStart B (k - 1) - t) 0) =
          q B.length (residualGap (listWord (B.length :: B.flatten)) s t 0) := by
      simpa [hDlen, hBlen] using hroot_reflect
    have hDlast : D.getD (k - 1) [] = [0] := by
      dsimp [D]
      rw [show k - 1 = (RB.dropLast.reverse).length + 0 by
        rw [List.length_reverse, List.length_dropLast, hRBlen]; omega]
      rw [getD_append_right (l₁ := RB.dropLast.reverse) (l₂ := [[0]]) 0]
      simp
    have hDsplit :
        ∑ i ∈ Finset.range D.length,
            wordCost q (D.getD i [])
              (blocksClamp D i (blocksStart B (k - 1) - s))
              (blocksClamp D i (blocksStart B (k - 1) - t)) =
          (∑ i ∈ Finset.range (k - 1),
              wordCost q (D.getD i [])
                (blocksClamp D i (blocksStart B (k - 1) - s))
                (blocksClamp D i (blocksStart B (k - 1) - t))) +
            q 0 0 := by
      let F : ℕ → ℝ := fun i =>
        wordCost q (D.getD i [])
          (blocksClamp D i (blocksStart B (k - 1) - s))
          (blocksClamp D i (blocksStart B (k - 1) - t))
      change (∑ i ∈ Finset.range D.length, F i) =
        (∑ i ∈ Finset.range (k - 1), F i) + q 0 0
      have hk : k - 1 + 1 = k := by omega
      conv_lhs => rw [hDlen, ← hk, Finset.sum_range_succ]
      dsimp only [F]
      rw [hDlast, wordCost_singleton_zero]
    have hBsplit :
        ∑ j ∈ Finset.range B.length,
            wordCost q (B.getD j []) (blocksClamp B j s) (blocksClamp B j t) =
          (∑ j ∈ Finset.range (k - 1),
              wordCost q (B.getD j []) (blocksClamp B j s) (blocksClamp B j t)) +
            wordCost q (Cactus.word rest) (blocksClamp B (k - 1) s)
              (blocksClamp B (k - 1) t) := by
      let G : ℕ → ℝ := fun j =>
        wordCost q (B.getD j []) (blocksClamp B j s) (blocksClamp B j t)
      change (∑ j ∈ Finset.range B.length, G j) =
        (∑ j ∈ Finset.range (k - 1), G j) +
          wordCost q (Cactus.word rest) (blocksClamp B (k - 1) s)
            (blocksClamp B (k - 1) t)
      have hk : k - 1 + 1 = k := by omega
      conv_lhs => rw [hBlen, ← hk, Finset.sum_range_succ]
      dsimp only [G]
      rw [hBget_last]
    rw [hmword, wordCost_dropLast_append hRexc q _ _]
    rw [hSmin, hTmin, hrest_eq, hafter_eq, hBdecomp]
    rw [hDsplit, hBsplit]
    rw [hroot_reflect', hsum_reflect]
    ring
  · intro x hx
    simp [CactusList.toList] at hx
  · intro x xs ihx ihxs y hy
    simp only [CactusList.toList, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact ihx
    · exact ihxs y hy

private lemma listWord_ofFn {n : ℕ} (f : Fin n → ℕ) (i : ℕ) :
    listWord (List.ofFn f) i = if h : i < n then f ⟨i, h⟩ else 0 := by
  unfold listWord
  by_cases h : i < n
  · rw [dite_eq_left h]
    have hlen : i < (List.ofFn f).length := by simpa using h
    rw [List.getD_eq_getElem (l := List.ofFn f) (d := 0) hlen]
    simp
  · rw [dite_eq_right h]
    exact getD_eq_zero_of_ge (by simpa using Nat.le_of_not_gt h)

private lemma ofFn_getD_eq {l : List ℕ} {n : ℕ} (h : l.length = n) :
    List.ofFn (fun j : Fin n => l.getD j.1 0) = l := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.getElem_ofFn]
    rw [List.getD_eq_getElem (l := l) (d := 0) (by simpa [h] using h2)]

private lemma wordCost_eq_sum_listWord (q : ℕ → ℝ → ℝ) (l : List ℕ) (s t : ℕ) :
    wordCost q l s t =
      ∑ i ∈ Finset.range l.length,
        q (listWord l i) (residualGap (listWord l) s t i) := rfl

private lemma cactusOfTree_eq_of_degrees {t s : BGW.PlaneTree} (h : t.degrees = s.degrees) :
    cactusOfTree t = cactusOfTree s := by
  have ht : t.increments = s.increments := by
    simp only [BGW.PlaneTree.increments, h]
  have hts : t = s := BGW.PlaneTree.increments_injective ht
  rw [hts]

private noncomputable def decodeTree {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) :
    BGW.PlaneTree :=
  Classical.choose (exists_tree_of_excursionWord hk)

private lemma decodeTree_degrees {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) :
    (decodeTree hk).degrees = List.ofFn (fun j : Fin n => k j) :=
  (Classical.choose_spec (exists_tree_of_excursionWord hk)).1

private noncomputable def decodeCactus {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) : Cactus :=
  cactusOfTree (decodeTree hk)

private lemma decodeCactus_valid {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) :
    Cactus.Valid (decodeCactus hk) :=
  cactusOfTree_valid _

private lemma word_decodeCactus {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) :
    Cactus.word (decodeCactus hk) = List.ofFn (fun j : Fin n => k j) := by
  dsimp [decodeCactus]
  rw [Cactus.word_cactusOfTree, decodeTree_degrees hk]

private lemma length_word_decodeCactus {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) :
    (Cactus.word (decodeCactus hk)).length = n := by
  rw [word_decodeCactus hk]
  simp

private lemma listWord_decodeCactus {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) :
    listWord (Cactus.word (decodeCactus hk)) = k := by
  funext i
  rw [word_decodeCactus hk, listWord_ofFn]
  by_cases hi : i < n
  · rw [dite_eq_left hi]
  · rw [dite_eq_right hi]
    exact (hk.1 i (le_of_not_gt hi)).symm

private noncomputable def wordReflection (n : ℕ) (k : ℕ → ℕ) : ℕ → ℕ :=
  if h : IsExcursionWord n k then
    listWord (Cactus.word (Cactus.mirror (decodeCactus h)))
  else k

private lemma wordReflection_eq {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) :
    wordReflection n k = listWord (Cactus.word (Cactus.mirror (decodeCactus hk))) := by
  dsimp [wordReflection]
  rw [dite_eq_left hk]

private lemma wordReflection_isExcursion {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) :
    IsExcursionWord n (wordReflection n k) := by
  rw [wordReflection_eq hk]
  have hc := decodeCactus_valid hk
  have h := Cactus.isExcursionWord_word (Cactus.mirror (decodeCactus hk))
    (Cactus.valid_mirror _ hc)
  have hlen : (Cactus.word (Cactus.mirror (decodeCactus hk))).length = n := by
    rw [Cactus.word_mirror_length, length_word_decodeCactus hk]
  simpa [hlen] using h

private lemma decodeCactus_wordReflection {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) :
    decodeCactus (wordReflection_isExcursion hk) =
      Cactus.mirror (decodeCactus hk) := by
  dsimp [decodeCactus]
  let c := cactusOfTree (decodeTree hk)
  have hcvalid : Cactus.Valid c := cactusOfTree_valid _
  rw [← Cactus.cactusOfTree_toTree (Cactus.mirror c) (Cactus.valid_mirror c hcvalid)]
  apply cactusOfTree_eq_of_degrees
  have hdegR := decodeTree_degrees (wordReflection_isExcursion hk)
  have hdegM := Cactus.degrees_toTree (Cactus.mirror c) (Cactus.valid_mirror c hcvalid)
  have hlen : (Cactus.word (Cactus.mirror c)).length = n := by
    dsimp [c]
    rw [Cactus.word_mirror_length, Cactus.word_cactusOfTree, decodeTree_degrees hk]
    simp
  have hof : List.ofFn (fun j : Fin n => wordReflection n k j.1) =
      Cactus.word (Cactus.mirror c) := by
    rw [wordReflection_eq hk]
    exact ofFn_getD_eq hlen
  rw [hdegR, hof, hdegM]

private lemma wordReflection_involutive {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) :
    wordReflection n (wordReflection n k) = k := by
  rw [wordReflection_eq (wordReflection_isExcursion hk),
    decodeCactus_wordReflection hk, Cactus.mirror_mirror, listWord_decodeCactus hk]

private lemma wordReflection_perm {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, wordReflection n k i = k (σ i) := by
  let c := decodeCactus hk
  have hwordc : Cactus.word c = List.ofFn (fun j : Fin n => k j) := word_decodeCactus hk
  have hwordlen : (Cactus.word c).length = n := by
    rw [hwordc]
    simp
  have hperm := (Cactus.word_mirror_perm c).symm
  obtain ⟨σ, hσ⟩ := exists_fin_perm_of_perm (d := 0) (l₁ := Cactus.word c)
    (l₂ := Cactus.word (Cactus.mirror c)) hperm
  let e : Fin (Cactus.word c).length ≃ Fin n := finCongr hwordlen
  let σn : Equiv.Perm (Fin n) := e.permCongr σ
  refine ⟨σn, ?_⟩
  intro i
  calc
    wordReflection n k i.1 =
        listWord (Cactus.word (Cactus.mirror c)) i.1 := congrFun (wordReflection_eq hk) i.1
    _ = (Cactus.word (Cactus.mirror c)).getD (e.symm i).1 0 := by
          rw [listWord, ← finCongr_symm_apply_coe hwordlen i]
    _ = (Cactus.word c).getD (σ (e.symm i)).1 0 := hσ (e.symm i)
    _ = (Cactus.word c).getD (σn i).1 0 := by
          simp only [σn, e, Equiv.permCongr_apply, finCongr_apply_coe]
    _ = k (σn i).1 := by
          simpa [listWord] using congrFun (listWord_decodeCactus hk) (σn i).1

private lemma wordReflection_cost {n : ℕ} {k : ℕ → ℕ} (hk : IsExcursionWord n k)
    (q : ℕ → ℝ → ℝ) (hq : ∀ m h, q m (m - h) = q m h) :
    ∀ s t, s < n → t < n →
      ∑ i ∈ Finset.range n, q (wordReflection n k i)
          (residualGap (wordReflection n k) (n - 1 - s) (n - 1 - t) i) =
        ∑ i ∈ Finset.range n, q (k i) (residualGap k s t i) := by
  intro s t hs ht
  let c := decodeCactus hk
  have hcvalid := decodeCactus_valid hk
  have hlen : (Cactus.word c).length = n := length_word_decodeCactus hk
  have hmwordlen : (Cactus.word (Cactus.mirror c)).length = n := by
    rw [Cactus.word_mirror_length, hlen]
  have hcost := cost_mirror q hq c hcvalid s t
    (by rw [hlen]; exact hs) (by rw [hlen]; exact ht)
  rw [hlen] at hcost
  have hL : wordCost q (Cactus.word (Cactus.mirror c)) (n - 1 - s) (n - 1 - t) =
      ∑ i ∈ Finset.range n, q (wordReflection n k i)
        (residualGap (wordReflection n k) (n - 1 - s) (n - 1 - t) i) := by
    rw [wordCost_eq_sum_listWord, hmwordlen]
    apply Finset.sum_congr rfl
    intro i _
    have hfun : listWord (Cactus.word (Cactus.mirror c)) = wordReflection n k :=
      (wordReflection_eq hk).symm
    rw [hfun]
  have hR : wordCost q (Cactus.word c) s t =
      ∑ i ∈ Finset.range n, q (k i) (residualGap k s t i) := by
    rw [wordCost_eq_sum_listWord, hlen]
    apply Finset.sum_congr rfl
    intro i _
    have hfun : listWord (Cactus.word c) = k := listWord_decodeCactus hk
    rw [hfun]
  rw [← hL, ← hR]
  exact hcost

end WordReflectionAux

/-- The reflection of the contour of the discrete looptree is an involution of the excursion words. It permutes the
degrees, and reverses the positions in the contribution of each cycle to the distances. The cost `c` is any function
of the length of the cycle and of the distance along it that does not depend on the arc chosen. -/
theorem exists_wordReflection (n : ℕ) : ∃ R : (ℕ → ℕ) → ℕ → ℕ, ∀ k, IsExcursionWord n k →
    IsExcursionWord n (R k) ∧ R (R k) = k ∧ (∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, R k i = k (σ i)) ∧
    ∀ c : ℕ → ℝ → ℝ, (∀ m h, c m (m - h) = c m h) → ∀ s t, s < n → t < n →
      ∑ i ∈ range n, c (R k i) (residualGap (R k) (n - 1 - s) (n - 1 - t) i) =
        ∑ i ∈ range n, c (k i) (residualGap k s t i) := by
  refine ⟨WordReflectionAux.wordReflection n, ?_⟩
  intro k hk
  refine ⟨WordReflectionAux.wordReflection_isExcursion hk,
    WordReflectionAux.wordReflection_involutive hk,
    WordReflectionAux.wordReflection_perm hk, ?_⟩
  intro c hc s t hs ht
  exact WordReflectionAux.wordReflection_cost hk c hc s t hs ht

end LevyMaps
