module

public import LevyMaps.Proofs.Theorem21.RecordSlots
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.MeasureTheory.Measure.Real

/-!
# The number of records of a uniform arrangement
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

/-- The number of child slots of a row is the sum of its degrees. -/
private lemma natCard_slot {m : ℕ} (x : Fin m → ℕ) :
    Nat.card (Slot x) = ∑ i, x i := by
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

/-- The number of enumerations of the child slots is the factorial of their number. -/
private lemma natCard_slotOrder {m : ℕ} (x : Fin m → ℕ) :
    Nat.card (SlotOrder x) = (∑ i, x i).factorial := by
  rw [Nat.card_eq_fintype_card]
  have hcard : Fintype.card (Slot x) = ∑ i, x i := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_slot x
  let e : Slot x ≃ Fin (∑ i, x i) := Fintype.equivFinOfCardEq hcard
  rw [Fintype.card_equiv e.symm, Fintype.card_fin]

/-- The probability of a set of enumerations is the ratio of its cardinal to the number of
enumerations. -/
private lemma slotProb_eq_fintype_card {m : ℕ} (x : Fin m → ℕ) (E : Set (SlotOrder x)) :
    slotProb x E =
      (Fintype.card {σ : SlotOrder x // σ ∈ E} : ℝ) / Fintype.card (SlotOrder x) := by
  rw [slotProb, Nat.card_eq_fintype_card (α := {σ : SlotOrder x // σ ∈ E}),
    Nat.card_eq_fintype_card (α := SlotOrder x)]

/-- The positions of `k` given child slots in an enumeration. -/
private def prefixPos {m : ℕ} (x : Fin m → ℕ) {k : ℕ} (s : Fin k → Slot x)
    (hs : Function.Injective s) (σ : SlotOrder x) :
    Fin k ↪ Fin (∑ i, x i) :=
  ⟨fun j => σ.symm (s j), fun j l h => hs (show s j = s l from σ.symm.injective h)⟩

/-- All the fibres of the map giving the positions of `k` slots have the same cardinal. -/
private lemma card_prefixPos_fiber {m k : ℕ} (x : Fin m → ℕ)
    (s : Fin k → Slot x) (hs : Function.Injective s)
    (u v : Fin k ↪ Fin (∑ i, x i)) :
    Fintype.card {σ : SlotOrder x // prefixPos x s hs σ = u} =
      Fintype.card {σ : SlotOrder x // prefixPos x s hs σ = v} := by
  classical
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair (α := Fin k) (β := Fin (∑ i, x i))
      u v u.injective v.injective
  let pre : SlotOrder x ≃ SlotOrder x :=
    { toFun := fun σ => τ.symm.trans σ
      invFun := fun σ => τ.trans σ
      left_inv := by
        intro σ
        apply Equiv.ext
        intro i
        simp [Equiv.trans_apply]
      right_inv := by
        intro σ
        apply Equiv.ext
        intro i
        simp [Equiv.trans_apply] }
  have hmap : ∀ σ, prefixPos x s hs σ = u → prefixPos x s hs (pre σ) = v := by
    intro σ hσ
    apply Function.Embedding.ext
    intro j
    apply Fin.ext
    have huj : σ.symm (s j) = u j :=
      congrArg (fun f : Fin k ↪ Fin (∑ i, x i) => f j) hσ
    have hpre : (pre σ).symm (s j) = τ (σ.symm (s j)) := by
      simp [pre, Equiv.trans_apply]
    change ((pre σ).symm (s j)).val = (v j).val
    rw [hpre, huj, hτ j]
  have hmap' : ∀ σ, prefixPos x s hs σ = v → prefixPos x s hs (pre.symm σ) = u := by
    intro σ hσ
    apply Function.Embedding.ext
    intro j
    apply Fin.ext
    have hvj : σ.symm (s j) = v j :=
      congrArg (fun f : Fin k ↪ Fin (∑ i, x i) => f j) hσ
    have hpre : (pre.symm σ).symm (s j) = τ.symm (σ.symm (s j)) := by
      simp [pre, Equiv.trans_apply]
    change ((pre.symm σ).symm (s j)).val = (u j).val
    rw [hpre, hvj, ← hτ j]
    simp
  exact Fintype.card_congr
    { toFun := fun ⟨σ, hσ⟩ => ⟨pre σ, hmap σ hσ⟩
      invFun := fun ⟨σ, hσ⟩ => ⟨pre.symm σ, hmap' σ hσ⟩
      left_inv := fun ⟨σ, _⟩ => Subtype.ext (pre.left_inv σ)
      right_inv := fun ⟨σ, _⟩ => Subtype.ext (pre.right_inv σ) }

/-- Under a uniform enumeration of the child slots, the positions of `k` distinct slots are
uniform among the injections of `k` positions into the row of slots. -/
private lemma slotProb_positions_eq {m k : ℕ} (x : Fin m → ℕ)
    (s : Fin k → Slot x) (hs : Function.Injective s)
    (P : (Fin k ↪ Fin (∑ i, x i)) → Prop) [DecidablePred P] :
    slotProb x {σ | P (prefixPos x s hs σ)} =
      ((Finset.univ.filter fun u : Fin k ↪ Fin (∑ i, x i) => P u).card : ℝ) /
        ((∑ i, x i).descFactorial k) := by
  classical
  let N := ∑ i, x i
  let Ω := SlotOrder x
  let Emb := Fin k ↪ Fin N
  let Ψ : Ω → Emb := fun σ => prefixPos x s hs σ
  let K : Finset Emb := Finset.univ.filter fun u => P u
  let sE : Finset Ω := Finset.univ.filter fun σ => P (Ψ σ)
  have hkN : k ≤ N := by
    have hcard := Fintype.card_le_of_injective s hs
    simpa [N, Fintype.card_fin, natCard_slot x] using hcard
  let u0 : Emb := Fin.castLEEmb hkN
  let c : ℕ := Fintype.card {σ : Ω // Ψ σ = u0}
  have hfiber : ∀ u : Emb, Fintype.card {σ : Ω // Ψ σ = u} = c := by
    intro u
    exact (card_prefixPos_fiber x s hs u0 u).symm
  have hΩcard : Fintype.card Ω = Fintype.card Emb * c := by
    have hsum : Fintype.card Ω = ∑ u : Emb, Fintype.card {σ : Ω // Ψ σ = u} := by
      rw [← Finset.card_univ]
      rw [Finset.card_eq_sum_card_fiberwise
        (f := Ψ) (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset Emb))
        (by intro σ _; exact Finset.mem_univ _)]
      apply Finset.sum_congr rfl
      intro u _
      rw [← Fintype.card_subtype]
    rw [hsum]
    simp [hfiber]
  have hsEcard : sE.card = K.card * c := by
    have hsum : sE.card = ∑ u ∈ K, (sE.filter fun σ => Ψ σ = u).card := by
      apply Finset.card_eq_sum_card_fiberwise
      intro σ hσ
      have hP : P (Ψ σ) := by simpa [sE] using hσ
      simp [K, hP]
    rw [hsum]
    have hterm : ∀ u ∈ K, (sE.filter fun σ => Ψ σ = u).card = c := by
      intro u hu
      have hP : P u := by simpa [K] using hu
      have hfilt : sE.filter (fun σ => Ψ σ = u) = Finset.univ.filter (fun σ : Ω => Ψ σ = u) := by
        ext σ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨_, h⟩
          exact h
        · intro h
          exact ⟨by simp [sE, h, hP], h⟩
      rw [hfilt, ← Fintype.card_subtype]
      exact hfiber u
    rw [Finset.sum_congr rfl hterm]
    simp
  have hprob : slotProb x {σ | P (prefixPos x s hs σ)} = (sE.card : ℝ) / Fintype.card Ω := by
    rw [slotProb]
    change (Nat.card {σ : Ω // σ ∈ {σ | P (Ψ σ)}} : ℝ) / (Nat.card Ω : ℝ) = _
    have hsub : Nat.card {σ : Ω // σ ∈ {σ | P (Ψ σ)}} = sE.card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rfl
    rw [hsub, Nat.card_eq_fintype_card]
  have hcpos : 0 < c := by
    have hΩfac : Fintype.card Ω = N.factorial := by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_slotOrder x
    have hΩpos : 0 < Fintype.card Ω := by
      rw [hΩfac]
      exact Nat.factorial_pos N
    have hEmbpos : 0 < Fintype.card Emb := by
      rw [Fintype.card_embedding_eq]
      simp
      exact hkN
    rw [hΩcard] at hΩpos
    exact Nat.pos_of_mul_pos_left hΩpos
  have hEmbcard : Fintype.card Emb = N.descFactorial k := by
    rw [Fintype.card_embedding_eq]
    simp
  rw [hprob]
  change (sE.card : ℝ) / (Fintype.card Ω : ℝ) =
    (K.card : ℝ) / (N.descFactorial k : ℝ)
  rw [hsEcard, hΩcard, hEmbcard, Nat.cast_mul, Nat.cast_mul]
  have hcR : (c : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hcpos)
  field_simp [hcR]

/-- Embeddings whose values all lie below `H` are embeddings into `Fin H`. -/
private def embLtEquiv {N H k : ℕ} (hH : H ≤ N) :
    {u : Fin k ↪ Fin N // ∀ j, (u j).val < H} ≃ (Fin k ↪ Fin H) where
  toFun u :=
    ⟨fun j => ⟨(u.1 j).val, u.2 j⟩, by
      intro i j hij
      apply u.1.injective
      exact Fin.ext (by simpa using congrArg (fun x : Fin H => x.val) hij)⟩
  invFun v :=
    ⟨⟨fun j => ⟨(v j).val, lt_of_lt_of_le (v j).isLt hH⟩, by
      intro i j hij
      apply v.injective
      exact Fin.ext (by simpa using congrArg (fun x : Fin N => x.val) hij)⟩, by
      intro j
      exact (v j).isLt⟩
  left_inv u := by
    ext j
    rfl
  right_inv v := by
    ext j
    rfl

/-- In a uniform enumeration, all the slots of a given finset are among the first `H` slots with
probability the ratio of falling factorials. -/
private lemma slotProb_contains_finset {m : ℕ} (x : Fin m → ℕ) {H : ℕ}
    (hH : H ≤ ∑ i, x i) (S : Finset (Slot x)) :
    slotProb x {σ | ∀ s ∈ S, (σ.symm s).val < H} =
      (H.descFactorial S.card : ℝ) / ((∑ i, x i).descFactorial S.card) := by
  classical
  let eS : Fin S.card ≃ S := S.equivFin.symm
  let s : Fin S.card → Slot x := fun j => (eS j : Slot x)
  have hs : Function.Injective s := by
    intro i j hij
    apply eS.injective
    exact Subtype.ext hij
  let P : (Fin S.card ↪ Fin (∑ i, x i)) → Prop := fun u => ∀ j, (u j).val < H
  have hpull : {σ : SlotOrder x | ∀ t ∈ S, (σ.symm t).val < H} =
      {σ | P (prefixPos x s hs σ)} := by
    ext σ
    constructor
    · intro hσ j
      exact hσ (s j) (eS j).2
    · intro hσ t ht
      have hraw : ((prefixPos x s hs σ) (eS.symm ⟨t, ht⟩)).val < H :=
        hσ (eS.symm ⟨t, ht⟩)
      change (σ.symm (s (eS.symm ⟨t, ht⟩))).val < H at hraw
      have hsj : s (eS.symm ⟨t, ht⟩) = t := by
        simp [s]
      simpa [hsj] using hraw
  rw [hpull, slotProb_positions_eq x s hs P]
  have hcard : (Finset.univ.filter fun u : Fin S.card ↪ Fin (∑ i, x i) => P u).card =
      H.descFactorial S.card := by
    have hfc : (Finset.univ.filter fun u : Fin S.card ↪ Fin (∑ i, x i) => P u).card =
        Fintype.card {u : Fin S.card ↪ Fin (∑ i, x i) // ∀ j, (u j).val < H} := by
      rw [Fintype.card_subtype]
    rw [hfc, Fintype.card_congr (embLtEquiv (N := ∑ i, x i) (H := H) (k := S.card) hH)]
    rw [Fintype.card_embedding_eq]
    simp
  rw [hcard]

/-- The parent of the slot at position `j` in an enumeration. -/
private def parentAt {m : ℕ} (x : Fin m → ℕ) (h : ℕ) (hN : h ≤ ∑ i, x i)
    (σ : SlotOrder x) : Fin h → Fin m :=
  fun j => (σ ⟨j.val, lt_of_lt_of_le j.isLt hN⟩).1

/-- Distinct parents in the first `h` slots is injectivity of `parentAt`. -/
private lemma nodup_slotPrefix_iff {m h : ℕ} (x : Fin m → ℕ) (hN : h ≤ ∑ i, x i)
    (σ : SlotOrder x) :
    ((slotPrefix σ h).map Prod.fst).Nodup ↔ Function.Injective (parentAt x h hN σ) := by
  classical
  have h1 : (slotPrefix σ h).map Prod.fst =
      List.ofFn (fun j : Fin h => (σ (Fin.castLE hN j)).1) := by
    rw [slotPrefix]
    rw [← Fin.ofFn_take_eq_take_ofFn hN
      (fun i : Fin (∑ i, x i) => ((σ i).1, ((σ i).2 : ℕ)))]
    rw [List.map_ofFn]
    rfl
  rw [h1, List.nodup_ofFn]
  rfl

/-- The slots of a given parent correspond to `Fin (x p)`. -/
private def slotParentFiberEquiv {m : ℕ} (x : Fin m → ℕ) (p : Fin m) :
    {s : Slot x // s.1 = p} ≃ Fin (x p) where
  toFun s := finCongr (congrArg x s.2) s.1.2
  invFun r := ⟨⟨p, r⟩, rfl⟩
  left_inv s := by
    rcases s with ⟨⟨i, r⟩, h⟩
    cases h
    rfl
  right_inv r := rfl

/-- A uniform enumeration puts `x p` positions at the slots of the parent `p`. -/
private lemma card_parent_fiber_eq {m : ℕ} (x : Fin m → ℕ) (σ : SlotOrder x) (p : Fin m) :
    (Finset.univ.filter fun k : Fin (∑ i, x i) => (σ k).1 = p).card = x p := by
  classical
  have h1 : Fintype.card {k : Fin (∑ i, x i) // (σ k).1 = p} =
      Fintype.card {s : Slot x // s.1 = p} :=
    Fintype.card_congr (Equiv.subtypeEquivOfSubtype (p := fun s : Slot x => s.1 = p) σ)
  have h2 : Fintype.card {s : Slot x // s.1 = p} = x p := by
    rw [Fintype.card_congr (slotParentFiberEquiv x p), Fintype.card_fin]
  rw [← Fintype.card_subtype]
  rw [h1, h2]

/-- If the first `h` parents are distinct and the parent `p` occurs at `j0 < h`, then the
parent `p` occurs `x p - 1` times from position `h` on. -/
private lemma card_ge_parent_eq {m h : ℕ} (x : Fin m → ℕ) (hN : h ≤ ∑ i, x i)
    (σ : SlotOrder x) (hD : Function.Injective (parentAt x h hN σ))
    (p : Fin m) (j0 : Fin h) (hp : parentAt x h hN σ j0 = p) :
    (Finset.univ.filter fun k : Fin (∑ i, x i) => h ≤ k.val ∧ (σ k).1 = p).card =
      x p - 1 := by
  classical
  let n := ∑ i, x i
  let A : Finset (Fin n) := Finset.univ.filter fun k => (σ k).1 = p
  let B : Finset (Fin n) := A.filter fun k => k.val < h
  let C : Finset (Fin n) := A.filter fun k => h ≤ k.val
  have hCeq : C = Finset.univ.filter fun k : Fin n => h ≤ k.val ∧ (σ k).1 = p := by
    ext k
    simp only [C, A, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hsplit : A.card = B.card + C.card := by
    have hcard := Finset.card_filter_add_card_filter_not (s := A) (p := fun k : Fin n => k.val < h)
    have hnot : A.filter (fun k => ¬ k.val < h) = C := by
      ext k
      simp [C]
    rw [hnot] at hcard
    exact hcard.symm
  have hAcard : A.card = x p := by
    simpa [A] using card_parent_fiber_eq x σ p
  let k0 : Fin n := ⟨j0.val, lt_of_lt_of_le j0.isLt hN⟩
  have hk0A : k0 ∈ A := by
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    change parentAt x h hN σ j0 = p
    exact hp
  have hBcard : B.card = 1 := by
    have hBeq : B = {k0} := by
      ext k
      simp only [B, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hpk, hkh⟩
        apply Fin.ext
        have hk : parentAt x h hN σ ⟨k.val, hkh⟩ = p := hpk
        have hjeq : (⟨k.val, hkh⟩ : Fin h) = j0 := hD (by rw [hk, hp])
        simpa [k0] using congrArg Fin.val hjeq
      · rintro rfl
        exact ⟨hp, j0.isLt⟩
    rw [hBeq]
    simp
  have hxpos : 0 < x p := by
    rw [← hAcard]
    exact Finset.card_pos.mpr ⟨k0, hk0A⟩
  have hCcard : C.card = x p - 1 := by omega
  rw [← hCeq]
  exact hCcard

/-- For a prefix with distinct parents, the excess `1 + ∑ (k_j - 1)` counts the positions from
`h` on whose parent occurs among the first `h` parents. -/
private lemma sum_used_count {m h : ℕ} (x : Fin m → ℕ) (hN : h ≤ ∑ i, x i)
    (σ : SlotOrder x) (hD : Function.Injective (parentAt x h hN σ)) :
    (Finset.univ.filter fun k : Fin (∑ i, x i) =>
        h ≤ k.val ∧
          (σ k).1 ∈ Finset.univ.image (fun j : Fin h => parentAt x h hN σ j)).card =
      ∑ j : Fin h, (x (parentAt x h hN σ j) - 1) := by
  classical
  let n := ∑ i, x i
  let U : Finset (Fin m) := Finset.univ.image (fun j : Fin h => parentAt x h hN σ j)
  let S : Finset (Fin n) := Finset.univ.filter fun k =>
    h ≤ k.val ∧ (σ k).1 ∈ U
  have hS : S.card = ∑ p ∈ U, (Finset.univ.filter fun k : Fin n =>
      h ≤ k.val ∧ (σ k).1 = p).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun k : Fin n => (σ k).1) (s := S) (t := U)
      (by
        intro k hk
        have hk' : h ≤ k.val ∧ (σ k).1 ∈ U := by
          simpa [S, Finset.mem_coe] using hk
        exact hk'.2)]
    apply Finset.sum_congr rfl
    intro p hp
    congr 1
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hge, _⟩, hpeq⟩
      exact ⟨hge, hpeq⟩
    · rintro ⟨hge, hpeq⟩
      exact ⟨⟨hge, by rw [hpeq]; exact hp⟩, hpeq⟩
  rw [hS]
  have hterm : ∀ p ∈ U, (Finset.univ.filter fun k : Fin n =>
      h ≤ k.val ∧ (σ k).1 = p).card = x p - 1 := by
    intro p hp
    obtain ⟨j0, _, hj0⟩ := Finset.mem_image.mp hp
    exact card_ge_parent_eq x hN σ hD p j0 hj0
  rw [Finset.sum_congr rfl hterm]
  change (∑ p ∈ Finset.univ.image (fun j : Fin h => parentAt x h hN σ j), (x p - 1)) =
    ∑ j : Fin h, (x (parentAt x h hN σ j) - 1)
  exact Finset.sum_image (by intro i _ j _ hij; exact hD hij)

/-- Swapping two positions of an enumeration. -/
private def swapPosEquiv {N : ℕ} {β : Type*} (i l : Fin N) :
    (Fin N ≃ β) ≃ (Fin N ≃ β) where
  toFun σ := (Equiv.swap i l).trans σ
  invFun σ := (Equiv.swap i l).trans σ
  left_inv σ := by
    apply Equiv.ext
    intro u
    simp [Equiv.trans_apply]
  right_inv σ := by
    apply Equiv.ext
    intro u
    simp [Equiv.trans_apply]

private lemma parentAt_swapPos {m h : ℕ} (x : Fin m → ℕ) (hle : h ≤ ∑ i, x i)
    (σ : SlotOrder x) {i l : Fin (∑ i, x i)} (hi : h ≤ i.val) (hl : h ≤ l.val)
    (j : Fin h) :
    parentAt x h hle (swapPosEquiv i l σ) j = parentAt x h hle σ j := by
  have hjval : j.val < ∑ i, x i := lt_of_lt_of_le j.isLt hle
  have hji : (⟨j.val, hjval⟩ : Fin (∑ i, x i)) ≠ i := by
    intro h'
    have := congrArg Fin.val h'
    simp at this
    omega
  have hjl : (⟨j.val, hjval⟩ : Fin (∑ i, x i)) ≠ l := by
    intro h'
    have := congrArg Fin.val h'
    simp at this
    omega
  simp [parentAt, swapPosEquiv, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hji hjl]

private lemma injective_parentAt_mono {m h : ℕ} (x : Fin m → ℕ) (hN : h < ∑ i, x i)
    (σ : SlotOrder x)
    (hnext : Function.Injective (parentAt x (h + 1) hN σ)) :
    Function.Injective (parentAt x h (le_of_lt hN) σ) := by
  intro i j hij
  have hij' : parentAt x (h + 1) hN σ ⟨i.val, by omega⟩ =
      parentAt x (h + 1) hN σ ⟨j.val, by omega⟩ := by
    simpa [parentAt] using hij
  have := congrArg Fin.val (hnext hij')
  exact Fin.ext this

private lemma excess_eq_count_real {m h : ℕ} (x : Fin m → ℕ) (hle : h ≤ ∑ i, x i)
    (σ : SlotOrder x) (hD : Function.Injective (parentAt x h hle σ)) :
    (∑ j : Fin h, ((x (parentAt x h hle σ j) : ℝ) - 1)) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (∑ i, x i) =>
        h ≤ k.val ∧
          (σ k).1 ∈ Finset.univ.image (fun j : Fin h => parentAt x h hle σ j)),
        (if (σ k).1 ∈ Finset.univ.image (fun j : Fin h => parentAt x h hle σ j)
          then (1 : ℝ) else 0) := by
  classical
  have hpos : ∀ j : Fin h, 1 ≤ x (parentAt x h hle σ j) := by
    intro j
    unfold parentAt
    have hlt := (σ ⟨j.val, lt_of_lt_of_le j.isLt hle⟩).2.isLt
    omega
  have hcast : (∑ j : Fin h, ((x (parentAt x h hle σ j) : ℝ) - 1)) =
      ((∑ j : Fin h, (x (parentAt x h hle σ j) - 1) : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.cast_sub (hpos j)]
    norm_num
  rw [hcast, ← sum_used_count x hle σ hD]
  let S : Finset (Fin (∑ i, x i)) := Finset.univ.filter fun k =>
    h ≤ k.val ∧
      (σ k).1 ∈ Finset.univ.image (fun j : Fin h => parentAt x h hle σ j)
  have hsum : (∑ k ∈ S,
        (if (σ k).1 ∈ Finset.univ.image (fun j : Fin h => parentAt x h hle σ j)
          then (1 : ℝ) else 0)) = (S.card : ℝ) := by
    have h1 : ∀ k ∈ S,
        (if (σ k).1 ∈ Finset.univ.image (fun j : Fin h => parentAt x h hle σ j)
          then (1 : ℝ) else 0) = (1 : ℝ) := by
      intro k hk
      have hk0 : h ≤ k.val ∧
          (σ k).1 ∈ Finset.univ.image (fun j : Fin h => parentAt x h hle σ j) := by
        simpa [S, Finset.mem_filter] using hk
      have hk' : (σ k).1 ∈ Finset.univ.image (fun j : Fin h => parentAt x h hle σ j) := hk0.2
      simp [hk']
    rw [Finset.sum_congr rfl h1]
    simp
  exact hsum.symm

/-- Over the class of prefixes with `h` distinct parents, the excess is `(n - h)` times the
number of prefixes where the next parent repeats. -/
private lemma sum_excess_eq {m h : ℕ} (x : Fin m → ℕ) (hN : h < ∑ i, x i) :
    (∑ σ : SlotOrder x,
        if Function.Injective (parentAt x h (le_of_lt hN) σ) then
          (∑ j : Fin h, ((x (parentAt x h (le_of_lt hN) σ j) : ℝ) - 1))
        else 0) =
      (((∑ i, x i) - h : ℕ) : ℝ) *
        (((Finset.univ.filter fun σ : SlotOrder x =>
            Function.Injective (parentAt x h (le_of_lt hN) σ)).card : ℝ) -
          ((Finset.univ.filter fun σ : SlotOrder x =>
            Function.Injective (parentAt x (h + 1) hN σ)).card : ℝ)) := by
  classical
  let n := ∑ i, x i
  let hle : h ≤ n := le_of_lt hN
  let C : Finset (SlotOrder x) :=
    Finset.univ.filter fun σ => Function.Injective (parentAt x h hle σ)
  let Cnext : Finset (SlotOrder x) :=
    Finset.univ.filter fun σ => Function.Injective (parentAt x (h + 1) hN σ)
  let k0 : Fin n := ⟨h, hN⟩
  let K : Finset (Fin n) := Finset.univ.filter fun k => h ≤ k.val
  let U (σ : SlotOrder x) : Finset (Fin m) :=
    Finset.univ.image (fun j : Fin h => parentAt x h hle σ j)
  have hsumC : (∑ σ : SlotOrder x,
        if Function.Injective (parentAt x h hle σ) then
          (∑ j : Fin h, ((x (parentAt x h hle σ j) : ℝ) - 1))
        else 0)
      = ∑ σ ∈ C, (∑ j : Fin h, ((x (parentAt x h hle σ j) : ℝ) - 1)) := by
    rw [← Finset.sum_filter]
  have hrewrite (σ : SlotOrder x) (hσ : σ ∈ C) :
      (∑ j : Fin h, ((x (parentAt x h hle σ j) : ℝ) - 1)) =
        ∑ k ∈ K, (if (σ k).1 ∈ U σ then (1 : ℝ) else 0) := by
    have hD : Function.Injective (parentAt x h hle σ) := by simpa [C] using hσ
    rw [excess_eq_count_real x hle σ hD]
    have hset : (Finset.univ.filter (fun k : Fin (∑ i, x i) =>
        h ≤ k.val ∧ (σ k).1 ∈ U σ)) = K.filter (fun k => (σ k).1 ∈ U σ) := by
      ext k
      simp [K, U, Finset.mem_filter]
    rw [hset]
    simp only [Finset.sum_boole, Finset.filter_filter]
    have hfilt : K.filter (fun k => (σ k).1 ∈ U σ ∧
        (σ k).1 ∈ Finset.image (fun j : Fin h => parentAt x h hle σ j) Finset.univ) =
        K.filter (fun k => (σ k).1 ∈ U σ) := by
      ext k
      simp [U]
    rw [hfilt]
  have hswap (k : Fin n) (hk : h ≤ k.val) :
      (∑ σ ∈ C, (if (σ k).1 ∈ U σ then (1 : ℝ) else 0)) =
      (∑ σ ∈ C, (if (σ k0).1 ∈ U σ then (1 : ℝ) else 0)) := by
    let e : SlotOrder x ≃ SlotOrder x := swapPosEquiv k0 k
    have hCinv : ∀ σ, σ ∈ C ↔ e σ ∈ C := by
      intro σ
      have heqfun : parentAt x h hle (e σ) = parentAt x h hle σ := by
        funext j
        exact parentAt_swapPos x hle σ (i := k0) (l := k) (by simp [k0]) hk j
      simp [C, e, heqfun]
    apply Finset.sum_bijective e e.bijective hCinv
    intro σ _
    have hU : U (e σ) = U σ := by
      have heqfun : parentAt x h hle (e σ) = parentAt x h hle σ := by
        funext j
        exact parentAt_swapPos x hle σ (i := k0) (l := k) (by simp [k0]) hk j
      simp [U, heqfun]
    have hkval : (e σ k0).1 = (σ k).1 := by
      simp [e, swapPosEquiv, k0, Equiv.trans_apply]
    rw [hU, hkval]
  have hKcard : K.card = n - h := by
    let I : Finset (Fin n) := Finset.univ.filter fun k => k.val < h
    have hI : I.card = h := by
      rw [show I = Finset.Iio (⟨h, hN⟩ : Fin n) by
        ext k
        simp [I, Fin.lt_def]]
      exact Fin.card_Iio _
    have hKcom : K = Iᶜ := by
      ext k
      simp [K, I]
    rw [hKcom, Finset.card_compl, Fintype.card_fin, hI]
  have hCnext_subset : Cnext ⊆ C := by
    intro σ hσ
    have hnext : Function.Injective (parentAt x (h + 1) hN σ) := by simpa [Cnext] using hσ
    exact (by simpa [C] using injective_parentAt_mono x hN σ hnext)
  have hfilter_eq : C.filter (fun σ => (σ k0).1 ∈ U σ) = C \ Cnext := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hσC, hσin⟩
      refine ⟨hσC, ?_⟩
      intro hσnext
      have hD : Function.Injective (parentAt x h hle σ) := by simpa [C] using hσC
      have hnext : Function.Injective (parentAt x (h + 1) hN σ) := by
        simpa [Cnext] using hσnext
      obtain ⟨j, _, hjmem⟩ := Finset.mem_image.mp hσin
      have hk0eq : parentAt x (h + 1) hN σ ⟨h, Nat.lt_succ_self h⟩ =
          parentAt x (h + 1) hN σ ⟨j.val, by omega⟩ := by
        simpa [parentAt, k0] using hjmem.symm
      have hidx := hnext hk0eq
      have := congrArg Fin.val hidx
      simp at this
      omega
    · rintro ⟨hσC, hσnot⟩
      refine ⟨hσC, ?_⟩
      have hD : Function.Injective (parentAt x h hle σ) := by simpa [C] using hσC
      by_contra hnotin
      apply hσnot
      simp only [Cnext, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i j hij
      by_cases hi : i.val = h
      · by_cases hj : j.val = h
        · apply Fin.ext; omega
        · exfalso
          have hjlt : j.val < h := by omega
          have : (σ k0).1 = parentAt x h hle σ ⟨j.val, hjlt⟩ := by
            simpa [parentAt, k0, hi] using hij
          apply hnotin
          apply Finset.mem_image.mpr
          exact ⟨⟨j.val, hjlt⟩, Finset.mem_univ _, this.symm⟩
      · by_cases hj : j.val = h
        · exfalso
          have hilt : i.val < h := by omega
          have : (σ k0).1 = parentAt x h hle σ ⟨i.val, hilt⟩ := by
            simpa [parentAt, k0, hj] using hij.symm
          apply hnotin
          apply Finset.mem_image.mpr
          exact ⟨⟨i.val, hilt⟩, Finset.mem_univ _, this.symm⟩
        · apply Fin.ext
          have hilt : i.val < h := by omega
          have hjlt : j.val < h := by omega
          have hij' : parentAt x h hle σ ⟨i.val, hilt⟩ =
              parentAt x h hle σ ⟨j.val, hjlt⟩ := by
            simpa [parentAt] using hij
          have := congrArg Fin.val (hD hij')
          simpa using this
  have hsumK : (∑ k ∈ K, (∑ σ ∈ C, (if (σ k).1 ∈ U σ then (1 : ℝ) else 0))) =
      (K.card : ℝ) * (∑ σ ∈ C, (if (σ k0).1 ∈ U σ then (1 : ℝ) else 0)) := by
    rw [Finset.sum_congr rfl (fun k hk => hswap k (by simpa [K] using hk))]
    rw [Finset.sum_const, nsmul_eq_mul]
  have hf0 : (∑ σ ∈ C, (if (σ k0).1 ∈ U σ then (1 : ℝ) else 0)) =
      ((C.card : ℝ) - (Cnext.card : ℝ)) := by
    rw [Finset.sum_boole]
    have hcard := Finset.card_sdiff_of_subset hCnext_subset
    have hsubcast : ((C.card - Cnext.card : ℕ) : ℝ) = (C.card : ℝ) - (Cnext.card : ℝ) := by
      rw [Nat.cast_sub (Finset.card_le_card hCnext_subset)]
    rw [hfilter_eq, hcard, hsubcast]
  calc
    (∑ σ : SlotOrder x,
        if Function.Injective (parentAt x h hle σ) then
          (∑ j : Fin h, ((x (parentAt x h hle σ j) : ℝ) - 1))
        else 0)
        = ∑ σ ∈ C, (∑ j : Fin h, ((x (parentAt x h hle σ j) : ℝ) - 1)) := hsumC
    _ = ∑ σ ∈ C, ∑ k ∈ K, (if (σ k).1 ∈ U σ then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro σ hσ
          exact hrewrite σ hσ
    _ = ∑ k ∈ K, ∑ σ ∈ C, (if (σ k).1 ∈ U σ then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
    _ = (K.card : ℝ) * (∑ σ ∈ C, (if (σ k0).1 ∈ U σ then (1 : ℝ) else 0)) := hsumK
    _ = (((n - h : ℕ) : ℝ)) * ((C.card : ℝ) - (Cnext.card : ℝ)) := by
          rw [hKcard, hf0]
    _ = (((∑ i, x i) - h : ℕ) : ℝ) *
        (((Finset.univ.filter fun σ : SlotOrder x =>
            Function.Injective (parentAt x h (le_of_lt hN) σ)).card : ℝ) -
          ((Finset.univ.filter fun σ : SlotOrder x =>
            Function.Injective (parentAt x (h + 1) hN σ)).card : ℝ)) := rfl

private lemma slotPrefix_excess_sum {m h : ℕ} (x : Fin m → ℕ) (hh : h ≤ ∑ i, x i)
    (σ : SlotOrder x) :
    ((slotPrefix σ h).map fun q => (x q.1 : ℝ) - 1).sum =
      ∑ j : Fin h, ((x (parentAt x h hh σ j) : ℝ) - 1) := by
  have h1 : (slotPrefix σ h).map (fun q : Fin m × ℕ => (x q.1 : ℝ) - 1) =
      List.ofFn (fun j : Fin h => (x (σ (Fin.castLE hh j)).1 : ℝ) - 1) := by
    rw [slotPrefix]
    rw [← Fin.ofFn_take_eq_take_ofFn hh
      (fun i : Fin (∑ i, x i) => ((σ i).1, ((σ i).2 : ℕ)))]
    rw [List.map_ofFn]
    rfl
  rw [h1, List.sum_ofFn]
  rfl

private def slotExcess {m : ℕ} (x : Fin m → ℕ) (h : ℕ) (σ : SlotOrder x) : ℝ :=
  1 + ((slotPrefix σ h).map fun q => (x q.1 : ℝ) - 1).sum

private lemma injective_parentAt_of_le {m h h' : ℕ} (x : Fin m → ℕ) (hle : h ≤ h')
    (h'N : h' ≤ ∑ i, x i) (hN : h ≤ ∑ i, x i) (σ : SlotOrder x)
    (hD : Function.Injective (parentAt x h' h'N σ)) :
    Function.Injective (parentAt x h hN σ) := by
  intro i j hij
  have hij' : parentAt x h' h'N σ ⟨i.val, by omega⟩ =
      parentAt x h' h'N σ ⟨j.val, by omega⟩ := by
    simpa [parentAt] using hij
  have := congrArg Fin.val (hD hij')
  exact Fin.ext this

private lemma slotExcess_eq_one_of_all {m : ℕ} (x : Fin m → ℕ)
    (hx : (∑ i, x i) + 1 = m) (σ : SlotOrder x)
    (hD : ((slotPrefix σ (∑ i, x i)).map Prod.fst).Nodup) :
    slotExcess x (∑ i, x i) σ = 1 := by
  let N := ∑ i, x i
  change slotExcess x N σ = 1
  have hDinj : Function.Injective (parentAt x N le_rfl σ) :=
    (nodup_slotPrefix_iff x le_rfl σ).mp hD
  have hexcess : ((slotPrefix σ N).map fun q => (x q.1 : ℝ) - 1).sum = 0 := by
    rw [slotPrefix_excess_sum x le_rfl σ]
    let pj : Fin N → Fin m := parentAt x N le_rfl σ
    change (∑ j : Fin N, ((x (pj j) : ℝ) - 1)) = 0
    have hsum_image : (∑ j : Fin N, x (pj j)) =
        ∑ p ∈ Finset.univ.image pj, x p := by
      symm
      exact Finset.sum_image (by intro i _ j _ hij; exact hDinj hij)
    have hle_total : (∑ p ∈ Finset.univ.image pj, x p) ≤ ∑ p : Fin m, x p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro p _ _; exact Nat.zero_le (x p)
    have hge : N ≤ ∑ j : Fin N, x (pj j) := by
      calc N = ∑ j : Fin N, (1 : ℕ) := by simp
        _ ≤ ∑ j : Fin N, x (pj j) := by
          apply Finset.sum_le_sum
          intro j _
          unfold pj parentAt
          have hlt := (σ ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩).2.isLt
          omega
    have hsum_eq : (∑ j : Fin N, x (pj j)) = ∑ j : Fin N, (1 : ℕ) := by
      have htotal : ∑ p : Fin m, x p = N := rfl
      simp at hge hsum_image hle_total ⊢
      omega
    have hall : ∀ j : Fin N, x (pj j) = 1 := by
      intro j0
      by_contra hne
      have hpoint : ∀ j : Fin N, 1 ≤ x (pj j) := by
        intro j
        unfold pj parentAt
        have hlt := (σ ⟨j.val, lt_of_lt_of_le j.isLt le_rfl⟩).2.isLt
        omega
      have hgt : (∑ j : Fin N, (1 : ℕ)) < ∑ j : Fin N, x (pj j) := by
        apply Finset.sum_lt_sum
        · intro j _; exact hpoint j
        · exact ⟨j0, Finset.mem_univ _, lt_of_le_of_ne (hpoint j0) (Ne.symm hne)⟩
      omega
    simp [hall]
  simp [slotExcess, hexcess]

/-- The probability of at least `H` records is at most twice the probability that the first `H` slots of a
uniform enumeration have distinct parents. -/
theorem measure_le_length_slotRecords_le {m : ℕ} (x : Fin m → ℕ) (hx : (∑ i, x i) + 1 = m)
    {H : ℕ} (hH : 1 ≤ H) (hHm : H ≤ ∑ i, x i) :
    (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
        {p | H ≤ (slotRecords x 0 (List.ofFn p)).length} ≤
      2 * slotProb x {σ | ((slotPrefix σ H).map Prod.fst).Nodup} := by
  classical
  let N := ∑ i, x i
  let μ := uniformOn (univ : Set (Equiv.Perm (Fin m)))
  let D : ℕ → SlotOrder x → Prop := fun h σ => ((slotPrefix σ h).map Prod.fst).Nodup
  let cR : ℕ → ℝ := fun h => ((Finset.univ.filter fun σ : SlotOrder x => D h σ).card : ℝ)
  have hN : N + 1 = m := hx
  have hNpos : 1 ≤ N := le_trans hH hHm
  have hmpos : (0 : ℝ) < m := by
    have : 0 < m := by omega
    exact_mod_cast this
  have D_of_le : ∀ {h h' : ℕ}, h ≤ h' → h' ≤ N → ∀ σ : SlotOrder x, D h' σ → D h σ := by
    intro h h' hle h'N σ hD
    have hhN : h ≤ N := le_trans hle h'N
    have hD' : Function.Injective (parentAt x h' h'N σ) :=
      (nodup_slotPrefix_iff x h'N σ).mp hD
    exact (nodup_slotPrefix_iff x hhN σ).mpr
      (injective_parentAt_of_le x hle h'N hhN σ hD')
  have hc_anti : ∀ {h h' : ℕ}, h ≤ h' → h' ≤ N → cR h' ≤ cR h := by
    intro h h' hle h'N
    have hfsub : (Finset.univ.filter fun σ : SlotOrder x => D h' σ) ⊆
        (Finset.univ.filter fun σ : SlotOrder x => D h σ) := by
      intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact D_of_le hle h'N σ hσ
    have hcard := Finset.card_le_card hfsub
    simp only [cR]
    exact_mod_cast hcard
  have hlaw (h : ℕ) (hh : h ≤ N) :
      μ.real {p : Equiv.Perm (Fin m) | (slotRecords x 0 (List.ofFn p)).length = h} =
        (∑ σ : SlotOrder x, if D h σ then slotExcess x h σ / (m : ℝ) else 0) /
          (Nat.card (SlotOrder x) : ℝ) := by
    have hres := slotRecords_law x hx h hh Set.univ
    have hset : {p : Equiv.Perm (Fin m) |
        slotRecords x 0 (List.ofFn p) ∈ (Set.univ : Set (List (Fin m × ℕ))) ∧
          (slotRecords x 0 (List.ofFn p)).length = h} =
        {p : Equiv.Perm (Fin m) | (slotRecords x 0 (List.ofFn p)).length = h} := by
      ext p
      simp
    rw [hset] at hres
    simpa [D, slotExcess] using hres
  have hmeas : μ.real {p : Equiv.Perm (Fin m) |
      H ≤ (slotRecords x 0 (List.ofFn p)).length} =
      ∑ h ∈ Finset.Icc H N,
        μ.real {p : Equiv.Perm (Fin m) | (slotRecords x 0 (List.ofFn p)).length = h} := by
    have hunion : {p : Equiv.Perm (Fin m) |
        H ≤ (slotRecords x 0 (List.ofFn p)).length} =
        ⋃ h ∈ Finset.Icc H N,
          {p : Equiv.Perm (Fin m) | (slotRecords x 0 (List.ofFn p)).length = h} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hp
        refine ⟨(slotRecords x 0 (List.ofFn p)).length, ?_, rfl⟩
        exact Finset.mem_Icc.mpr ⟨hp, (length_slotRecords_le x p).2⟩
      · rintro ⟨h, hmem, hlen⟩
        have hm := Finset.mem_Icc.mp hmem
        rw [hlen]
        exact hm.1
    rw [hunion]
    apply measureReal_biUnion_finset
    · intro h1 h1mem h2 h2mem hne
      apply Set.disjoint_left.mpr
      intro p hp1 hp2
      simp only [Set.mem_ofPred_eq] at hp1 hp2
      exact hne (hp1.symm.trans hp2)
    · intro h _
      change MeasurableSet[⊤] _
      exact MeasurableSpace.measurableSet_top
    · intro h _
      finiteness
  have hc_eq (h : ℕ) (hh : h ≤ N) :
      cR h = ((Finset.univ.filter fun σ : SlotOrder x =>
        Function.Injective (parentAt x h hh σ)).card : ℝ) := by
    have hf : (Finset.univ.filter fun σ : SlotOrder x => D h σ) =
        (Finset.univ.filter fun σ : SlotOrder x =>
          Function.Injective (parentAt x h hh σ)) := by
      ext σ
      simp [D, nodup_slotPrefix_iff x hh σ]
    simp [cR, hf]
  have hsum_excess (h : ℕ) (hNlt : h < N) :
      (∑ σ : SlotOrder x, if D h σ then slotExcess x h σ - 1 else 0) =
        ((N - h : ℕ) : ℝ) * (cR h - cR (h + 1)) := by
    let hh : h ≤ N := le_of_lt hNlt
    have hnext : h + 1 ≤ N := Nat.succ_le_of_lt hNlt
    have hpt : ∀ σ : SlotOrder x,
        (if D h σ then slotExcess x h σ - 1 else 0) =
        (if Function.Injective (parentAt x h hh σ) then
          (∑ j : Fin h, ((x (parentAt x h hh σ j) : ℝ) - 1)) else 0) := by
      intro σ
      by_cases hD : D h σ
      · have hInj : Function.Injective (parentAt x h hh σ) :=
          (nodup_slotPrefix_iff x hh σ).mp hD
        simp [hD, hInj, slotExcess, slotPrefix_excess_sum x hh σ]
      · have hInj : ¬ Function.Injective (parentAt x h hh σ) :=
          fun h' => hD ((nodup_slotPrefix_iff x hh σ).mpr h')
        simp [hD, hInj]
    rw [Finset.sum_congr rfl (fun σ _ => hpt σ)]
    rw [sum_excess_eq x (h := h) hNlt]
    rw [← hc_eq h hh, ← hc_eq (h + 1) hnext]
  have ha_bound (h : ℕ) (hHh : H ≤ h) (hNlt : h < N) :
      (∑ σ : SlotOrder x, if D h σ then slotExcess x h σ / (m : ℝ) else 0) ≤
        (cR h - cR (h + 1)) + (1 / (m : ℝ)) * cR h := by
    have hh : h ≤ N := le_of_lt hNlt
    have hdecomp :
        (∑ σ : SlotOrder x, if D h σ then slotExcess x h σ / (m : ℝ) else 0) =
          (1 / (m : ℝ)) * (∑ σ, if D h σ then slotExcess x h σ - 1 else 0) +
          (1 / (m : ℝ)) * (∑ σ, if D h σ then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro σ _
      by_cases hD : D h σ
      · simp [hD]
        field_simp [ne_of_gt hmpos]; ring
      · simp [hD]
    have hones : (∑ σ : SlotOrder x, if D h σ then (1 : ℝ) else 0) = cR h := by
      rw [Finset.sum_boole]
    have hstep : ((N - h : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hmpos]
      have hle : N - h ≤ m := by omega
      exact_mod_cast hle
    have hnonneg : 0 ≤ cR h - cR (h + 1) :=
      sub_nonneg.mpr (hc_anti (Nat.le_succ h) (Nat.succ_le_of_lt hNlt))
    have hmul : (1 / (m : ℝ)) * (((N - h : ℕ) : ℝ) * (cR h - cR (h + 1))) ≤
        cR h - cR (h + 1) := by
      have h1 := mul_le_mul_of_nonneg_right hstep hnonneg
      calc
        (1 / (m : ℝ)) * (((N - h : ℕ) : ℝ) * (cR h - cR (h + 1)))
            = (((N - h : ℕ) : ℝ) / (m : ℝ)) * (cR h - cR (h + 1)) := by ring
        _ ≤ 1 * (cR h - cR (h + 1)) := h1
        _ = cR h - cR (h + 1) := by ring
    rw [hdecomp, hsum_excess h hNlt, hones]
    linarith
  have ha_N :
      (∑ σ : SlotOrder x, if D N σ then slotExcess x N σ / (m : ℝ) else 0) ≤
        (1 / (m : ℝ)) * cR N := by
    have hpt : ∀ σ : SlotOrder x,
        (if D N σ then slotExcess x N σ / (m : ℝ) else 0) =
          (1 / (m : ℝ)) * (if D N σ then (1 : ℝ) else 0) := by
      intro σ
      by_cases hD : D N σ
      · have h1 := slotExcess_eq_one_of_all x hx σ hD
        simp [hD]
        rw [h1]
        ring
      · simp [hD]
    have hones : (∑ σ : SlotOrder x, if D N σ then (1 : ℝ) else 0) = cR N := by
      rw [Finset.sum_boole]
    rw [Finset.sum_congr rfl (fun σ _ => hpt σ), ← Finset.mul_sum, hones]
  have hsum_split :
      (∑ h ∈ Finset.Icc H N,
        (∑ σ : SlotOrder x, if D h σ then slotExcess x h σ / (m : ℝ) else 0)) =
      (∑ h ∈ Finset.Icc H (N - 1),
        (∑ σ : SlotOrder x, if D h σ then slotExcess x h σ / (m : ℝ) else 0)) +
      (∑ σ : SlotOrder x, if D N σ then slotExcess x N σ / (m : ℝ) else 0) := by
    have hNsub : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
    have h := Finset.sum_Icc_succ_top (a := H) (b := N - 1)
      (by omega : H ≤ (N - 1) + 1)
      (fun h => ∑ σ : SlotOrder x,
        if D h σ then slotExcess x h σ / (m : ℝ) else 0)
    rw [hNsub] at h
    exact h
  have hIcc_le :
      (∑ h ∈ Finset.Icc H (N - 1),
        (∑ σ : SlotOrder x, if D h σ then slotExcess x h σ / (m : ℝ) else 0)) ≤
      ∑ h ∈ Finset.Icc H (N - 1),
        ((cR h - cR (h + 1)) + (1 / (m : ℝ)) * cR h) := by
    apply Finset.sum_le_sum
    intro h hmem
    have hm := Finset.mem_Icc.mp hmem
    exact ha_bound h hm.1 (by omega)
  have htel : (∑ h ∈ Finset.Icc H (N - 1), (cR h - cR (h + 1))) = cR H - cR N := by
    by_cases hHeq : H = N
    · subst hHeq
      have hempty : Finset.Icc N (N - 1) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro k hk
        have hk' := Finset.mem_Icc.mp hk
        omega
      rw [hempty]
      simp
    · have hHlt : H < N := lt_of_le_of_ne hHm hHeq
      have hNsub : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
      have h := Finset.sum_Icc_sub (m := H) (n := N - 1) (by omega) (f := cR)
      rw [hNsub] at h
      have hneg : (∑ h ∈ Finset.Icc H (N - 1), (cR h - cR (h + 1))) =
          - ∑ h ∈ Finset.Icc H (N - 1), (cR (h + 1) - cR h) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro h _
        ring
      rw [hneg, h]
      ring
  have hsum_cR_le : (∑ h ∈ Finset.Icc H N, cR h) ≤ (m : ℝ) * cR H := by
    calc
      (∑ h ∈ Finset.Icc H N, cR h) ≤ ∑ h ∈ Finset.Icc H N, cR H := by
        apply Finset.sum_le_sum
        intro h hmem
        have hm := Finset.mem_Icc.mp hmem
        exact hc_anti hm.1 hm.2
      _ = (((Finset.Icc H N).card : ℕ) : ℝ) * cR H := by
        simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * cR H := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have hsub : Finset.Icc H N ⊆ Finset.range (N + 1) := by
          intro k hk
          simp at hk ⊢
          omega
        have hcardle : (Finset.Icc H N).card ≤ m := by
          have hc : (Finset.Icc H N).card ≤ N + 1 := by
            have h := Finset.card_le_card hsub
            rw [Finset.card_range] at h
            exact h
          have hNm : N + 1 = m := hx
          omega
        exact_mod_cast hcardle
  have hIn :
      (∑ σ : SlotOrder x, ∑ h ∈ Finset.Icc H N,
        if D h σ then slotExcess x h σ / (m : ℝ) else 0) ≤ 2 * cR H := by
    rw [Finset.sum_comm]
    rw [hsum_split]
    have hstep := add_le_add hIcc_le ha_N
    have hsum_cR : (∑ h ∈ Finset.Icc H (N - 1), cR h) + cR N =
        ∑ h ∈ Finset.Icc H N, cR h := by
      have hNsub : N - 1 + 1 = N := Nat.sub_add_cancel hNpos
      have h := Finset.sum_Icc_succ_top (a := H) (b := N - 1)
        (by omega : H ≤ (N - 1) + 1) cR
      rw [hNsub] at h
      exact h.symm
    have hRHS : (∑ h ∈ Finset.Icc H (N - 1),
          ((cR h - cR (h + 1)) + (1 / (m : ℝ)) * cR h)) +
        (1 / (m : ℝ)) * cR N ≤
        cR H + (1 / (m : ℝ)) * (∑ h ∈ Finset.Icc H N, cR h) := by
      rw [Finset.sum_add_distrib, htel, ← Finset.mul_sum]
      calc
        (cR H - cR N) + (1 / (m : ℝ)) * (∑ h ∈ Finset.Icc H (N - 1), cR h) +
            (1 / (m : ℝ)) * cR N
            = (cR H - cR N) + (1 / (m : ℝ)) *
                ((∑ h ∈ Finset.Icc H (N - 1), cR h) + cR N) := by ring
        _ = (cR H - cR N) + (1 / (m : ℝ)) * (∑ h ∈ Finset.Icc H N, cR h) := by rw [hsum_cR]
        _ ≤ cR H + (1 / (m : ℝ)) * (∑ h ∈ Finset.Icc H N, cR h) := by
          have hcN : 0 ≤ cR N := by positivity
          linarith
    calc
      (∑ h ∈ Finset.Icc H (N - 1),
          (∑ σ : SlotOrder x, if D h σ then slotExcess x h σ / (m : ℝ) else 0)) +
        (∑ σ : SlotOrder x, if D N σ then slotExcess x N σ / (m : ℝ) else 0)
          ≤ (∑ h ∈ Finset.Icc H (N - 1),
              ((cR h - cR (h + 1)) + (1 / (m : ℝ)) * cR h)) +
              (1 / (m : ℝ)) * cR N := hstep
      _ ≤ cR H + (1 / (m : ℝ)) * (∑ h ∈ Finset.Icc H N, cR h) := hRHS
      _ ≤ cR H + (1 / (m : ℝ)) * ((m : ℝ) * cR H) := by
        have hle := mul_le_mul_of_nonneg_left hsum_cR_le (by positivity : 0 ≤ 1 / (m : ℝ))
        linarith
      _ = 2 * cR H := by
        field_simp [ne_of_gt hmpos]
        ring
  have hTpos : (0 : ℝ) < (Nat.card (SlotOrder x) : ℝ) := by
    have hfac : Nat.card (SlotOrder x) = N.factorial := natCard_slotOrder x
    rw [hfac]
    exact_mod_cast Nat.factorial_pos N
  have hslotProbH : slotProb x {σ | ((slotPrefix σ H).map Prod.fst).Nodup} =
      cR H / (Nat.card (SlotOrder x) : ℝ) := by
    rw [slotProb]
    change (Nat.card {σ : SlotOrder x // D H σ} : ℝ) /
        (Nat.card (SlotOrder x) : ℝ) = cR H / (Nat.card (SlotOrder x) : ℝ)
    congr 1
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  calc
    μ.real {p : Equiv.Perm (Fin m) | H ≤ (slotRecords x 0 (List.ofFn p)).length}
        = ∑ h ∈ Finset.Icc H N,
            μ.real {p : Equiv.Perm (Fin m) | (slotRecords x 0 (List.ofFn p)).length = h} := hmeas
    _ = ∑ h ∈ Finset.Icc H N,
          (∑ σ : SlotOrder x, if D h σ then slotExcess x h σ / (m : ℝ) else 0) /
            (Nat.card (SlotOrder x) : ℝ) := by
          apply Finset.sum_congr rfl
          intro h hmem
          exact hlaw h (Finset.mem_Icc.mp hmem).2
    _ = (∑ σ : SlotOrder x, ∑ h ∈ Finset.Icc H N,
            if D h σ then slotExcess x h σ / (m : ℝ) else 0) /
          (Nat.card (SlotOrder x) : ℝ) := by
          rw [← Finset.sum_div]
          congr 1
          rw [Finset.sum_comm]
    _ ≤ (2 * cR H) / (Nat.card (SlotOrder x) : ℝ) := by
          apply div_le_div_of_nonneg_right hIn (le_of_lt hTpos)
    _ = 2 * slotProb x {σ | ((slotPrefix σ H).map Prod.fst).Nodup} := by
          rw [hslotProbH]
          ring

private lemma smallDegreeEnergy_sup {m : ℕ} (x : Fin m → ℕ) :
    smallDegreeEnergy (Finset.univ.sup x) x =
      ∑ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1) := by
  unfold smallDegreeEnergy
  have hf : Finset.univ.filter (fun i : Fin m => x i ≤ Finset.univ.sup x) = Finset.univ := by
    ext i
    simp [Finset.le_sup (f := x) (Finset.mem_univ i)]
  rw [hf]

private def slotAvg {m : ℕ} (x : Fin m → ℕ) (f : SlotOrder x → ℝ) : ℝ :=
  (∑ σ : SlotOrder x, f σ) / (Nat.card (SlotOrder x) : ℝ)

private lemma slotAvg_indicator {m : ℕ} (x : Fin m → ℕ) (E : Set (SlotOrder x)) :
    slotAvg x (fun σ => if σ ∈ E then (1 : ℝ) else 0) = slotProb x E := by
  classical
  rw [slotAvg, slotProb]
  rw [Finset.sum_boole]
  congr 1
  rw [Nat.card_eq_fintype_card (α := {σ : SlotOrder x // σ ∈ E}), Fintype.card_subtype]

private lemma slotAvg_sum {m : ℕ} (x : Fin m → ℕ) {ι : Type*} (s : Finset ι)
    (f : ι → SlotOrder x → ℝ) :
    slotAvg x (fun σ => ∑ e ∈ s, f e σ) = ∑ e ∈ s, slotAvg x (f e) := by
  simp only [slotAvg]
  rw [Finset.sum_comm]
  rw [Finset.sum_div]

private lemma slotAvg_add {m : ℕ} (x : Fin m → ℕ) (f g : SlotOrder x → ℝ) :
    slotAvg x (fun σ => f σ + g σ) = slotAvg x f + slotAvg x g := by
  simp only [slotAvg, Finset.sum_add_distrib, add_div]

private lemma slotAvg_smul {m : ℕ} (x : Fin m → ℕ) (c : ℝ) (f : SlotOrder x → ℝ) :
    slotAvg x (fun σ => c * f σ) = c * slotAvg x f := by
  rw [slotAvg, slotAvg, ← Finset.mul_sum, mul_div_assoc]

private lemma slotAvg_const {m : ℕ} (x : Fin m → ℕ) (c : ℝ) :
    slotAvg x (fun _ => c) = c := by
  rw [slotAvg]
  have hcard : Nat.card (SlotOrder x) = Fintype.card (SlotOrder x) :=
    Nat.card_eq_fintype_card
  rw [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hT : (Fintype.card (SlotOrder x) : ℝ) ≠ 0 := by
    rw [← hcard]
    have hfac := natCard_slotOrder x
    rw [hfac]
    exact_mod_cast Nat.factorial_ne_zero _
  field_simp [hT]

private lemma slotAvg_le {m : ℕ} (x : Fin m → ℕ) {f g : SlotOrder x → ℝ}
    (h : ∀ σ, f σ ≤ g σ) : slotAvg x f ≤ slotAvg x g := by
  rw [slotAvg, slotAvg]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro σ _
  exact h σ

/-- An ordered pair of distinct child slots with the same parent. -/
private abbrev PairIdx {m : ℕ} (x : Fin m → ℕ) :=
  Σ i : Fin m, {p : Fin (x i) × Fin (x i) // p.1 ≠ p.2}

private def pairSlot1 {m : ℕ} (x : Fin m → ℕ) (e : PairIdx x) : Slot x :=
  ⟨e.1, e.2.1.1⟩

private def pairSlot2 {m : ℕ} (x : Fin m → ℕ) (e : PairIdx x) : Slot x :=
  ⟨e.1, e.2.1.2⟩

private lemma pairSlot_ne {m : ℕ} (x : Fin m → ℕ) (e : PairIdx x) :
    pairSlot1 x e ≠ pairSlot2 x e := by
  rcases e with ⟨i, ⟨⟨r1, r2⟩, hne⟩⟩
  intro h
  simp [pairSlot1, pairSlot2] at h
  exact hne h

private lemma card_pairIdx {m : ℕ} (x : Fin m → ℕ) :
    Fintype.card (PairIdx x) = ∑ i : Fin m, x i * (x i - 1) := by
  classical
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have h1 : Fintype.card {p : Fin (x i) × Fin (x i) // p.1 ≠ p.2} =
      ((Finset.univ : Finset (Fin (x i))).offDiag).card := by
    rw [Fintype.card_subtype]
    congr 1
    ext p
    simp [Finset.mem_offDiag]
  rw [h1, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
  have hk : (x i) * (x i - 1) + x i = (x i) * (x i) := by
    cases hx : x i with
    | zero => simp
    | succ n => simp [Nat.succ_mul, Nat.mul_succ]
  omega

private lemma pairIdx_card_cast {m : ℕ} (x : Fin m → ℕ) :
    (Fintype.card (PairIdx x) : ℝ) =
      ∑ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1) := by
  rw [card_pairIdx]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hprod : ((x i * (x i - 1) : ℕ) : ℝ) =
      (x i : ℝ) * ((x i : ℝ) - 1) := by
    cases h : x i with
    | zero => simp
    | succ n => simp [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  exact hprod

private lemma pairIdx_ext {m : ℕ} (x : Fin m → ℕ) {e f : PairIdx x}
    (hpar : e.1 = f.1)
    (h1 : e.2.1.1.val = f.2.1.1.val) (h2 : e.2.1.2.val = f.2.1.2.val) : e = f := by
  rcases e with ⟨i, ⟨⟨a, b⟩, hab⟩⟩
  rcases f with ⟨j, ⟨⟨c, d⟩, hcd⟩⟩
  simp only at hpar
  subst j
  have hac : a = c := Fin.ext h1
  have hbd : b = d := Fin.ext h2
  subst hac
  subst hbd
  rfl

private def swapPair {m : ℕ} (x : Fin m → ℕ) (e : PairIdx x) : PairIdx x :=
  ⟨e.1, ⟨(e.2.1.2, e.2.1.1), fun h => e.2.2 h.symm⟩⟩

private def shareSlot {m : ℕ} (x : Fin m → ℕ) (e f : PairIdx x) : Prop :=
  pairSlot1 x f = pairSlot1 x e ∨ pairSlot1 x f = pairSlot2 x e ∨
    pairSlot2 x f = pairSlot1 x e ∨ pairSlot2 x f = pairSlot2 x e

private def sameUnderlying {m : ℕ} (x : Fin m → ℕ) (e f : PairIdx x) : Prop :=
  (pairSlot1 x f = pairSlot1 x e ∧ pairSlot2 x f = pairSlot2 x e) ∨
    (pairSlot1 x f = pairSlot2 x e ∧ pairSlot2 x f = pairSlot1 x e)

private lemma parent_eq_of_share {m : ℕ} (x : Fin m → ℕ) {e f : PairIdx x}
    (h : shareSlot x e f) : f.1 = e.1 := by
  rcases h with h | h | h | h <;> exact congrArg (fun s : Slot x => s.1) h

private lemma sameUnderlying_eq_or_swap {m : ℕ} (x : Fin m → ℕ) {e f : PairIdx x}
    (h : sameUnderlying x e f) : f = e ∨ f = swapPair x e := by
  rcases e with ⟨i, ⟨⟨r1, r2⟩, hr⟩⟩
  rcases f with ⟨j, ⟨⟨s1, s2⟩, hs⟩⟩
  simp only [sameUnderlying, pairSlot1, pairSlot2] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hj : j = i := congrArg (fun s : Slot x => s.1) h1
    have h1v : s1.val = r1.val := congrArg (fun s : Slot x => s.2.val) h1
    have h2v : s2.val = r2.val := congrArg (fun s : Slot x => s.2.val) h2
    left
    exact pairIdx_ext x hj h1v h2v
  · have hj : j = i := congrArg (fun s : Slot x => s.1) h1
    have h1v : s1.val = r2.val := congrArg (fun s : Slot x => s.2.val) h1
    have h2v : s2.val = r1.val := congrArg (fun s : Slot x => s.2.val) h2
    right
    exact pairIdx_ext x hj h1v h2v

private lemma card_sameUnderlying_le {m : ℕ} (x : Fin m → ℕ) :
    (Finset.univ.filter fun q : PairIdx x × PairIdx x => sameUnderlying x q.1 q.2).card ≤
      2 * Fintype.card (PairIdx x) := by
  classical
  let S : Finset (PairIdx x × PairIdx x) :=
    Finset.univ.filter fun q => sameUnderlying x q.1 q.2
  let A : Finset (PairIdx x × PairIdx x) :=
    Finset.univ.image fun e : PairIdx x => (e, e)
  let B : Finset (PairIdx x × PairIdx x) :=
    Finset.univ.image fun e : PairIdx x => (e, swapPair x e)
  have hsub : S ⊆ A ∪ B := by
    intro q hq
    have hsq : sameUnderlying x q.1 q.2 := by simpa [S] using hq
    rcases sameUnderlying_eq_or_swap x hsq with h | h
    · apply Finset.mem_union_left
      refine Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, ?_⟩
      exact Prod.ext rfl h.symm
    · apply Finset.mem_union_right
      refine Finset.mem_image.mpr ⟨q.1, Finset.mem_univ _, ?_⟩
      exact Prod.ext rfl h.symm
  calc
    S.card ≤ (A ∪ B).card := Finset.card_le_card hsub
    _ ≤ A.card + B.card := Finset.card_union_le A B
    _ = Fintype.card (PairIdx x) + Fintype.card (PairIdx x) := by
      congr 1
      · exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)
      · exact Finset.card_image_of_injective _ (fun a b h => congrArg Prod.fst h)
    _ = 2 * Fintype.card (PairIdx x) := by ring

private def rankToB {m : ℕ} (x : Fin m → ℕ) {i : Fin m} (r : Fin (x i)) :
    Fin (Finset.univ.sup x) :=
  Fin.castLE (Finset.le_sup (f := x) (Finset.mem_univ i)) r

private def shareCode {m : ℕ} (x : Fin m → ℕ) (e f : PairIdx x) :
    Bool × Bool × Fin (Finset.univ.sup x) :=
  if f.2.1.1.val = e.2.1.1.val then
    (true, true, rankToB x f.2.1.2)
  else if f.2.1.2.val = e.2.1.1.val then
    (true, false, rankToB x f.2.1.1)
  else if f.2.1.1.val = e.2.1.2.val then
    (false, true, rankToB x f.2.1.2)
  else
    (false, false, rankToB x f.2.1.1)

private lemma shareCode_spec {m : ℕ} (x : Fin m → ℕ) {e f : PairIdx x}
    (hshare : shareSlot x e f) :
    let c := shareCode x e f
    f.1 = e.1 ∧
      ((c.1 = true ∧ c.2.1 = true) →
        f.2.1.1.val = e.2.1.1.val ∧ c.2.2.val = f.2.1.2.val) ∧
      ((c.1 = true ∧ c.2.1 = false) →
        f.2.1.2.val = e.2.1.1.val ∧ c.2.2.val = f.2.1.1.val) ∧
      ((c.1 = false ∧ c.2.1 = true) →
        f.2.1.1.val = e.2.1.2.val ∧ c.2.2.val = f.2.1.2.val) ∧
      ((c.1 = false ∧ c.2.1 = false) →
        f.2.1.2.val = e.2.1.2.val ∧ c.2.2.val = f.2.1.1.val) := by
  dsimp only
  have hpar := parent_eq_of_share x hshare
  have hne : e.2.1.2.val ≠ e.2.1.1.val := by
    intro h
    exact e.2.2 (Fin.ext h).symm
  by_cases h1 : f.2.1.1.val = e.2.1.1.val
  · have hc : shareCode x e f = (true, true, rankToB x f.2.1.2) := by simp [shareCode, h1]
    rw [hc]
    simp [hpar, h1, rankToB]
  · by_cases h2 : f.2.1.2.val = e.2.1.1.val
    · have hc : shareCode x e f = (true, false, rankToB x f.2.1.1) := by
        simp [shareCode, h1, h2]
      rw [hc]
      simp [hpar, h2, rankToB]
    · by_cases h3 : f.2.1.1.val = e.2.1.2.val
      · have hc : shareCode x e f = (false, true, rankToB x f.2.1.2) := by
          simp [shareCode, h2, h3, hne]
        rw [hc]
        simp [hpar, h3, rankToB]
      · have h4 : f.2.1.2.val = e.2.1.2.val := by
          rcases hshare with hs | hs | hs | hs
          · have hsval := congrArg (fun s : Slot x => s.2.val) hs
            simp [pairSlot1] at hsval
            exact absurd hsval h1
          · have hsval := congrArg (fun s : Slot x => s.2.val) hs
            simp [pairSlot1, pairSlot2] at hsval
            exact absurd hsval h3
          · have hsval := congrArg (fun s : Slot x => s.2.val) hs
            simp [pairSlot2, pairSlot1] at hsval
            exact absurd hsval h2
          · have hsval := congrArg (fun s : Slot x => s.2.val) hs
            simpa [pairSlot2] using hsval
        have hc : shareCode x e f = (false, false, rankToB x f.2.1.1) := by
          simp [shareCode, h1, h2, h3]
        rw [hc]
        simp [hpar, h4, rankToB]

private lemma shareCode_inj {m : ℕ} (x : Fin m → ℕ) {e f g : PairIdx x}
    (hf : shareSlot x e f) (hg : shareSlot x e g)
    (hcode : shareCode x e f = shareCode x e g) : f = g := by
  have hpar : f.1 = g.1 :=
    (parent_eq_of_share x hf).trans (parent_eq_of_share x hg).symm
  have hsf := shareCode_spec x hf
  have hsg := shareCode_spec x hg
  dsimp only at hsf hsg
  rcases hc : shareCode x e f with ⟨b1, b2, r⟩
  rw [hc] at hsf
  rw [← hcode, hc] at hsg
  rcases hsf with ⟨_, hf1, hf2, hf3, hf4⟩
  rcases hsg with ⟨_, hg1, hg2, hg3, hg4⟩
  apply pairIdx_ext x hpar
  · cases b1 <;> cases b2 <;> simp_all
  · cases b1 <;> cases b2 <;> simp_all

private lemma card_share_le {m : ℕ} (x : Fin m → ℕ) :
    (Finset.univ.filter fun q : PairIdx x × PairIdx x => shareSlot x q.1 q.2).card ≤
      4 * Fintype.card (PairIdx x) * (Finset.univ.sup x) := by
  classical
  let S : Finset (PairIdx x × PairIdx x) :=
    Finset.univ.filter fun q => shareSlot x q.1 q.2
  let T : Finset (PairIdx x × Bool × Bool × Fin (Finset.univ.sup x)) := Finset.univ
  let f : PairIdx x × PairIdx x → PairIdx x × Bool × Bool × Fin (Finset.univ.sup x) :=
    fun q => (q.1, (shareCode x q.1 q.2).1, (shareCode x q.1 q.2).2.1,
      (shareCode x q.1 q.2).2.2)
  have hinj : (S : Set _).InjOn f := by
    rintro ⟨e, f₁⟩ hq ⟨e', g⟩ hq' hcode
    have hfe : shareSlot x e f₁ := by simpa [S] using hq
    have hge : shareSlot x e' g := by simpa [S] using hq'
    simp only [f, Prod.mk.injEq] at hcode
    rcases hcode with ⟨rfl, hb1, hb2, hr⟩
    have hcode' : shareCode x e f₁ = shareCode x e g := by
      apply Prod.ext
      · exact hb1
      · apply Prod.ext
        · exact hb2
        · exact hr
    have hfg := shareCode_inj x hfe hge hcode'
    simp [hfg]
  have hmaps : Set.MapsTo f (S : Set _) (T : Set _) := by
    intro q hq
    simp [T]
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  rw [Finset.card_univ] at hcard
  have htarget : Fintype.card (PairIdx x × Bool × Bool × Fin (Finset.univ.sup x)) =
      4 * Fintype.card (PairIdx x) * (Finset.univ.sup x) := by
    simp [Fintype.card_prod, Fintype.card_bool]
    ring
  calc
    S.card ≤ Fintype.card (PairIdx x × Bool × Bool × Fin (Finset.univ.sup x)) := hcard
    _ = 4 * Fintype.card (PairIdx x) * (Finset.univ.sup x) := htarget

private lemma card_union_le_three {α : Type*} [DecidableEq α] {A B : Finset α}
    (hA : A.card = 2) (hB : B.card = 2) (h : (A ∩ B).Nonempty) :
    (A ∪ B).card ≤ 3 := by
  obtain ⟨x, hx⟩ := h
  have hxmem := Finset.mem_inter.mp hx
  have hsub : A ∪ B ⊆ insert x ((A.erase x) ∪ (B.erase x)) := by
    intro y hy
    rcases Finset.mem_union.mp hy with hA' | hB'
    · by_cases hyx : y = x
      · subst hyx; simp
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hyx, hA'⟩))))
    · by_cases hyx : y = x
      · subst hyx; simp
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hyx, hB'⟩))))
  have hcardA : (A.erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hxmem.1, hA]
  have hcardB : (B.erase x).card = 1 := by
    rw [Finset.card_erase_of_mem hxmem.2, hB]
  have hxnot : x ∉ (A.erase x) ∪ (B.erase x) := by
    simp [Finset.mem_erase]
  have hc : (insert x ((A.erase x) ∪ (B.erase x))).card =
      1 + ((A.erase x) ∪ (B.erase x)).card := by
    rw [Finset.card_insert_of_notMem hxnot]
    omega
  calc
    (A ∪ B).card ≤ (insert x ((A.erase x) ∪ (B.erase x))).card := Finset.card_le_card hsub
    _ = 1 + ((A.erase x) ∪ (B.erase x)).card := hc
    _ ≤ 1 + ((A.erase x).card + (B.erase x).card) := by
          gcongr
          exact Finset.card_union_le _ _
    _ = 3 := by omega

private def pairSlots {m : ℕ} (x : Fin m → ℕ) (e : PairIdx x) : Finset (Slot x) :=
  {pairSlot1 x e, pairSlot2 x e}

private lemma card_pairSlots {m : ℕ} (x : Fin m → ℕ) (e : PairIdx x) :
    (pairSlots x e).card = 2 := by
  unfold pairSlots
  rw [Finset.card_insert_of_notMem]
  · simp
  · simp [pairSlot_ne x e]

private def pairInd {m : ℕ} (x : Fin m → ℕ) (H : ℕ) (e : PairIdx x)
    (σ : SlotOrder x) : ℝ :=
  if ∀ s ∈ pairSlots x e, (σ.symm s).val < H then (1 : ℝ) else 0

private lemma slotAvg_pairInd {m : ℕ} (x : Fin m → ℕ) {H : ℕ}
    (hHN : H ≤ ∑ i, x i) (e : PairIdx x) :
    slotAvg x (pairInd x H e) =
      (H.descFactorial 2 : ℝ) / ((∑ i, x i).descFactorial 2 : ℝ) := by
  let E : Set (SlotOrder x) := {σ | ∀ s ∈ pairSlots x e, (σ.symm s).val < H}
  have hfun : pairInd x H e = fun σ => if σ ∈ E then (1 : ℝ) else 0 := by
    funext σ
    simp [pairInd, E]
  have hsum : slotAvg x (fun σ => if σ ∈ E then (1 : ℝ) else 0) = slotProb x E := by
    rw [slotAvg, slotProb]
    have hcard : (∑ σ : SlotOrder x, (if σ ∈ E then (1 : ℝ) else 0)) =
        ((Finset.univ.filter fun σ : SlotOrder x => σ ∈ E).card : ℝ) := by
      rw [Finset.sum_boole]
    rw [hcard]
    congr 1
    rw [Nat.card_eq_fintype_card (α := {σ : SlotOrder x // σ ∈ E}), Fintype.card_subtype]
  have hE : slotProb x E =
      (H.descFactorial 2 : ℝ) / ((∑ i, x i).descFactorial 2 : ℝ) := by
    change slotProb x {σ | ∀ s ∈ pairSlots x e, (σ.symm s).val < H} = _
    rw [slotProb_contains_finset x hHN (pairSlots x e), card_pairSlots]
  rw [hfun, hsum, hE]

private lemma pairInd_mul {m : ℕ} (x : Fin m → ℕ) (H : ℕ) (e f : PairIdx x) :
    (fun σ => pairInd x H e σ * pairInd x H f σ) =
      fun σ => if ∀ s ∈ pairSlots x e ∪ pairSlots x f,
        (σ.symm s).val < H then (1 : ℝ) else 0 := by
  funext σ
  unfold pairInd
  by_cases he : ∀ s ∈ pairSlots x e, (σ.symm s).val < H
  · by_cases hf : ∀ s ∈ pairSlots x f, (σ.symm s).val < H
    · have hu : ∀ s ∈ pairSlots x e ∪ pairSlots x f, (σ.symm s).val < H := by
        intro s hs
        rcases Finset.mem_union.mp hs with h | h
        · exact he s h
        · exact hf s h
      rw [ite_eq_left he, ite_eq_left hf, ite_eq_left hu]
      norm_num
    · have hnu : ¬ ∀ s ∈ pairSlots x e ∪ pairSlots x f, (σ.symm s).val < H := by
        intro h
        apply hf
        intro s hs
        exact h s (Finset.mem_union_right _ hs)
      rw [ite_eq_left he, ite_eq_right hf, ite_eq_right hnu]
      norm_num
  · have hnu : ¬ ∀ s ∈ pairSlots x e ∪ pairSlots x f, (σ.symm s).val < H := by
      intro h
      apply he
      intro s hs
      exact h s (Finset.mem_union_left _ hs)
    rw [ite_eq_right he, ite_eq_right hnu]
    norm_num

private lemma pairSlots_eq_of_sameUnderlying {m : ℕ} (x : Fin m → ℕ) {e f : PairIdx x}
    (h : sameUnderlying x e f) : pairSlots x f = pairSlots x e := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · ext s; simp [pairSlots, h1, h2]
  · ext s; simp [pairSlots, h1, h2, or_comm]

private lemma sameUnderlying_of_pairSlots_eq {m : ℕ} (x : Fin m → ℕ) {e f : PairIdx x}
    (h : pairSlots x f = pairSlots x e) : sameUnderlying x e f := by
  have h1 : pairSlot1 x f ∈ pairSlots x e := by
    rw [← h]; simp [pairSlots]
  have h2 : pairSlot2 x f ∈ pairSlots x e := by
    rw [← h]; simp [pairSlots]
  simp only [pairSlots, Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have hne := pairSlot_ne x f
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · exact Or.inl ⟨h1, h2⟩
  · rcases h2 with h2 | h2
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hne

private lemma card_union_of_sameUnderlying {m : ℕ} (x : Fin m → ℕ) {e f : PairIdx x}
    (h : sameUnderlying x e f) :
    (pairSlots x e ∪ pairSlots x f).card = 2 := by
  rw [pairSlots_eq_of_sameUnderlying x h, Finset.union_self, card_pairSlots]

private lemma card_union_of_share_not_same {m : ℕ} (x : Fin m → ℕ) {e f : PairIdx x}
    (hs : shareSlot x e f) (hns : ¬ sameUnderlying x e f) :
    (pairSlots x e ∪ pairSlots x f).card = 3 := by
  have hinter : (pairSlots x e ∩ pairSlots x f).Nonempty := by
    rcases hs with h | h | h | h
    · exact ⟨pairSlot1 x e, by simp [pairSlots, h.symm]⟩
    · exact ⟨pairSlot2 x e, by simp [pairSlots, h.symm]⟩
    · exact ⟨pairSlot1 x e, by simp [pairSlots, h.symm]⟩
    · exact ⟨pairSlot2 x e, by simp [pairSlots, h.symm]⟩
  have hle3 := card_union_le_three (card_pairSlots x e) (card_pairSlots x f) hinter
  have hge2 : 2 ≤ (pairSlots x e ∪ pairSlots x f).card := by
    calc
      2 = (pairSlots x e).card := (card_pairSlots x e).symm
      _ ≤ (pairSlots x e ∪ pairSlots x f).card :=
          Finset.card_le_card Finset.subset_union_left
  have hne2 : (pairSlots x e ∪ pairSlots x f).card ≠ 2 := by
    intro hcard
    have hAcard := card_pairSlots x e
    have hAeq : pairSlots x e = pairSlots x e ∪ pairSlots x f :=
      Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
    have hBsub : pairSlots x f ⊆ pairSlots x e := by
      intro s hs
      have hu : s ∈ pairSlots x e ∪ pairSlots x f := Finset.mem_union_right _ hs
      rw [hAeq]
      exact hu
    have hBeq : pairSlots x f = pairSlots x e :=
      Finset.eq_of_subset_of_card_le hBsub (by rw [card_pairSlots, card_pairSlots])
    exact hns (sameUnderlying_of_pairSlots_eq x hBeq)
  omega

private lemma card_union_of_not_share {m : ℕ} (x : Fin m → ℕ) {e f : PairIdx x}
    (hs : ¬ shareSlot x e f) :
    (pairSlots x e ∪ pairSlots x f).card = 4 := by
  have hdisj : Disjoint (pairSlots x e) (pairSlots x f) := by
    rw [Finset.disjoint_left]
    intro s hse hsf
    simp only [pairSlots, Finset.mem_insert, Finset.mem_singleton] at hse hsf
    rcases hse with rfl | rfl <;> rcases hsf with h | h
    · exact hs (Or.inl h.symm)
    · exact hs (Or.inr (Or.inr (Or.inl h.symm)))
    · exact hs (Or.inr (Or.inl h.symm))
    · exact hs (Or.inr (Or.inr (Or.inr h.symm)))
  rw [Finset.card_union_of_disjoint hdisj, card_pairSlots, card_pairSlots]

private lemma sum_ite_const {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] (c : ℝ) :
    (∑ q : α, if p q then c else 0) = ((Finset.univ.filter p).card : ℝ) * c := by
  classical
  rw [← Finset.sum_filter]
  simp [Finset.sum_const, nsmul_eq_mul]

private lemma descFactorial_cast_two {n : ℕ} (hn : 2 ≤ n) :
    (n.descFactorial 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
  have h : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [Nat.cast_mul, h]
  ring

private lemma descFactorial_cast_three {n : ℕ} (hn : 3 ≤ n) :
    (n.descFactorial 3 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) := by
  rw [show (3 : ℕ) = 2 + 1 by rfl, Nat.descFactorial_succ,
    show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ, Nat.descFactorial_one]
  have h1 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [Nat.cast_mul, Nat.cast_mul, h1, h2]
  ring

private lemma descFactorial_cast_four {n : ℕ} (hn : 4 ≤ n) :
    (n.descFactorial 4 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) := by
  have h4 : n.descFactorial 4 = (n - 3) * n.descFactorial 3 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, Nat.descFactorial_succ]
  have h3 : n.descFactorial 3 = (n - 2) * n.descFactorial 2 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, Nat.descFactorial_succ]
  have h2 : n.descFactorial 2 = (n - 1) * n.descFactorial 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.descFactorial_succ]
  rw [h4, h3, h2, Nat.descFactorial_one]
  have h1 : ((n - 3 : ℕ) : ℝ) = (n : ℝ) - 3 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h2' : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have h3' : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h1, h2', h3']
  ring

private lemma ratio_desc_two {H N : ℕ} (hH : 2 ≤ H) (hN : 2 ≤ N) :
    (H.descFactorial 2 : ℝ) / (N.descFactorial 2 : ℝ) =
      (H : ℝ) * ((H : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  rw [descFactorial_cast_two hH, descFactorial_cast_two hN]

private lemma ratio_desc_three {H N : ℕ} (hH : 3 ≤ H) (hN : 3 ≤ N) :
    (H.descFactorial 3 : ℝ) / (N.descFactorial 3 : ℝ) =
      (H : ℝ) * ((H : ℝ) - 1) * ((H : ℝ) - 2) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by
  rw [descFactorial_cast_three hH, descFactorial_cast_three hN]

private lemma ratio_desc_four {H N : ℕ} (hH : 4 ≤ H) (hN : 4 ≤ N) :
    (H.descFactorial 4 : ℝ) / (N.descFactorial 4 : ℝ) =
      (H : ℝ) * ((H : ℝ) - 1) * ((H : ℝ) - 2) * ((H : ℝ) - 3) /
        ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3)) := by
  rw [descFactorial_cast_four hH, descFactorial_cast_four hN]
private lemma smallDegreeEnergy_le_sq {m : ℕ} (x : Fin m → ℕ) :
    smallDegreeEnergy (Finset.univ.sup x) x ≤ ((∑ i, x i : ℕ) : ℝ) ^ 2 := by
  rw [smallDegreeEnergy_sup]
  let N : ℕ := ∑ i, x i
  have hNsum : (∑ i : Fin m, (x i : ℝ)) = (N : ℝ) := by simp [N]
  have hterm : ∀ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1) ≤ (x i : ℝ) * (N : ℝ) := by
    intro i
    have hxi0 : 0 ≤ (x i : ℝ) := Nat.cast_nonneg _
    have hxiN : (x i : ℝ) ≤ (N : ℝ) := by
      have := Finset.single_le_sum (f := x) (fun j _ => Nat.zero_le (x j))
        (Finset.mem_univ i)
      exact_mod_cast this
    have hsub : (x i : ℝ) - 1 ≤ (N : ℝ) := by linarith
    exact mul_le_mul_of_nonneg_left hsub hxi0
  calc
    (∑ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1))
        ≤ ∑ i : Fin m, (x i : ℝ) * (N : ℝ) :=
          Finset.sum_le_sum (fun i _ => hterm i)
    _ = (∑ i : Fin m, (x i : ℝ)) * (N : ℝ) := by rw [Finset.sum_mul]
    _ = (N : ℝ) ^ 2 := by rw [hNsum]; ring

private lemma h2_lower_real {h n : ℝ} (hh : 2 ≤ h) (hhn : h ≤ n) :
    h ^ 2 / (2 * n ^ 2) ≤ h * (h - 1) / (n * (n - 1)) := by
  have hn : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hden1 : 0 < n * (n - 1) := mul_pos hn hn1
  have hden2 : 0 < 2 * n ^ 2 := by positivity
  rw [div_le_div_iff₀ hden2 hden1]
  have hbr : 0 ≤ n * (h - 2) + h := by nlinarith
  have hint : 0 ≤ h * n * (n * (h - 2) + h) := by
    apply mul_nonneg (mul_nonneg (by linarith) (le_of_lt hn))
    exact hbr
  nlinarith [hint]

private lemma h3_upper_real {h n : ℝ} (hh : 4 ≤ h) (hn : 4 ≤ n) :
    h * (h - 1) * (h - 2) / (n * (n - 1) * (n - 2)) ≤ 4 * (h / n) ^ 3 := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  have hdenpos : 0 < n * (n - 1) * (n - 2) := by positivity
  have hnum_nonneg : 0 ≤ h * (h - 1) * (h - 2) := by
    apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hnum_le : h * (h - 1) * (h - 2) ≤ h ^ 3 := by
    have hdiff : h ^ 3 - h * (h - 1) * (h - 2) = h * (3 * h - 2) := by ring
    have hnonneg : 0 ≤ h * (3 * h - 2) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [hdiff, hnonneg]
  have hden_ge : n ^ 3 / 4 ≤ n * (n - 1) * (n - 2) := by
    have hdiff : 4 * (n * (n - 1) * (n - 2)) - n ^ 3 = n * (3 * n ^ 2 - 12 * n + 8) := by
      ring
    have hq : 0 ≤ 3 * n ^ 2 - 12 * n + 8 := by
      have hnm2 : 0 ≤ n - 2 := by linarith
      have hsq : 0 ≤ (n - 2) * (n - 2) := mul_nonneg hnm2 hnm2
      nlinarith [hsq]
    have hnonneg : 0 ≤ n * (3 * n ^ 2 - 12 * n + 8) :=
      mul_nonneg (by linarith) hq
    nlinarith [hdiff, hnonneg]
  have hdenpos4 : 0 < n ^ 3 / 4 := by positivity
  calc
    h * (h - 1) * (h - 2) / (n * (n - 1) * (n - 2))
        ≤ h ^ 3 / (n * (n - 1) * (n - 2)) :=
          div_le_div_of_nonneg_right hnum_le (le_of_lt hdenpos)
    _ ≤ h ^ 3 / (n ^ 3 / 4) :=
          div_le_div_of_nonneg_left (by positivity) hdenpos4 hden_ge
    _ = 4 * (h / n) ^ 3 := by
          field_simp [ne_of_gt hn0]

private lemma h4_le_h2_sq_real {h n : ℝ} (hh : 4 ≤ h) (hn : 4 ≤ n) (hhn : h ≤ n) :
    h * (h - 1) * (h - 2) * (h - 3) / (n * (n - 1) * (n - 2) * (n - 3)) ≤
      (h * (h - 1) / (n * (n - 1))) ^ 2 := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  have hn2 : 0 < n - 2 := by linarith
  have hn3 : 0 < n - 3 := by linarith
  have hdenpos : 0 < n * (n - 1) * (n - 2) * (n - 3) := by positivity
  have hsqpos : 0 < (n * (n - 1)) ^ 2 := by positivity
  rw [div_pow, div_le_div_iff₀ hdenpos hsqpos]
  have hbr : 0 ≤ 4 * h * n - 6 * h - 6 * n + 6 := by
    have h1 : 0 ≤ h - 4 := by linarith
    have h2 : 0 ≤ n - 4 := by linarith
    nlinarith [mul_nonneg h1 h2]
  have hfac1 : 0 ≤ h * (h - 1) := mul_nonneg (by linarith) (by linarith)
  have hfac2 : 0 ≤ n * (n - 1) := mul_nonneg (by linarith) (by linarith)
  have hnh : 0 ≤ n - h := by linarith
  have hfac12 : 0 ≤ h * (h - 1) * n * (n - 1) := by
    exact mul_nonneg (mul_nonneg hfac1 (le_of_lt hn0)) (by linarith)
  have hnonneg : 0 ≤ h * (h - 1) * n * (n - 1) *
      ((n - h) * (4 * h * n - 6 * h - 6 * n + 6)) :=
    mul_nonneg hfac12 (mul_nonneg hnh hbr)
  have hdiff : (h * (h - 1)) ^ 2 * (n * (n - 1) * (n - 2) * (n - 3)) -
      h * (h - 1) * (h - 2) * (h - 3) * (n * (n - 1)) ^ 2 =
      h * (h - 1) * n * (n - 1) *
        ((n - h) * (4 * h * n - 6 * h - 6 * n + 6)) := by ring
  nlinarith [hdiff, hnonneg]

private lemma nodup_iff_pairInd_sum_zero {m : ℕ} (x : Fin m → ℕ) {H : ℕ}
    (hHN : H ≤ ∑ i, x i) (σ : SlotOrder x) :
    ((slotPrefix σ H).map Prod.fst).Nodup ↔
      (∑ e : PairIdx x, pairInd x H e σ) = 0 := by
  classical
  constructor
  · intro hD
    have hInj : Function.Injective (parentAt x H hHN σ) :=
      (nodup_slotPrefix_iff x hHN σ).mp hD
    apply Finset.sum_eq_zero
    intro e _
    unfold pairInd
    rw [ite_eq_right]
    intro hcond
    let a := σ.symm (pairSlot1 x e)
    let b := σ.symm (pairSlot2 x e)
    have ha : a.val < H := hcond (pairSlot1 x e) (by simp [pairSlots])
    have hb : b.val < H := hcond (pairSlot2 x e) (by simp [pairSlots])
    have hab : a ≠ b := by
      intro h
      exact pairSlot_ne x e (σ.symm.injective h)
    let j : Fin H := ⟨a.val, ha⟩
    let k : Fin H := ⟨b.val, hb⟩
    have hjk : j ≠ k := by
      intro h
      apply hab
      exact Fin.ext (congrArg (fun x : Fin H => x.val) h)
    have hsj : σ ⟨j.val, lt_of_lt_of_le j.isLt hHN⟩ = pairSlot1 x e := by
      simp only [j, a]
      exact σ.apply_symm_apply _
    have hsk : σ ⟨k.val, lt_of_lt_of_le k.isLt hHN⟩ = pairSlot2 x e := by
      simp only [k, b]
      exact σ.apply_symm_apply _
    have hpar : parentAt x H hHN σ j = parentAt x H hHN σ k := by
      simp [parentAt, hsj, hsk, pairSlot1, pairSlot2]
    exact hjk (hInj hpar)
  · intro hsum
    by_contra hD
    have hnotinj : ¬ Function.Injective (parentAt x H hHN σ) := by
      intro hinj
      exact hD ((nodup_slotPrefix_iff x hHN σ).mpr hinj)
    have hex : ∃ i j : Fin H, parentAt x H hHN σ i = parentAt x H hHN σ j ∧ i ≠ j := by
      by_contra hnone
      apply hnotinj
      intro i j hij
      by_contra hijne
      exact hnone ⟨i, j, hij, hijne⟩
    obtain ⟨j, k, hjk_eq, hjk_ne⟩ := hex
    let posJ : Fin (∑ i, x i) := ⟨j.val, lt_of_lt_of_le j.isLt hHN⟩
    let posK : Fin (∑ i, x i) := ⟨k.val, lt_of_lt_of_le k.isLt hHN⟩
    have hs_ne : σ posJ ≠ σ posK := by
      intro h
      apply hjk_ne
      apply Fin.ext
      have hpos : posJ = posK := σ.injective h
      exact congrArg (fun x : Fin (∑ i, x i) => x.val) hpos
    have hst_parent : (σ posJ).1 = (σ posK).1 := by
      simpa [posJ, posK, parentAt] using hjk_eq
    let e : PairIdx x :=
      ⟨(σ posJ).1, ⟨((σ posJ).2, finCongr (congrArg x hst_parent.symm) (σ posK).2),
        by
          intro h
          apply hs_ne
          apply Sigma.ext hst_parent
          exact (Fin.heq_ext_iff (congrArg x hst_parent)).mpr
            (by simpa using congrArg Fin.val h)⟩⟩
    have he1 : pairSlot1 x e = σ posJ := by
      unfold pairSlot1
      apply Sigma.ext rfl
      exact HEq.rfl
    have he2 : pairSlot2 x e = σ posK := by
      change (⟨(σ posJ).1, finCongr (congrArg x hst_parent.symm) (σ posK).2⟩ : Slot x) =
        σ posK
      apply Sigma.ext
      · exact hst_parent
      · exact (Fin.heq_ext_iff (congrArg x hst_parent)).mpr (by simp)
    have hcond : ∀ s ∈ pairSlots x e, (σ.symm s).val < H := by
      intro s hs
      simp only [pairSlots, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · rw [he1, σ.symm_apply_apply]; exact j.isLt
      · rw [he2, σ.symm_apply_apply]; exact k.isLt
    have hpair : pairInd x H e σ = 1 := by
      unfold pairInd
      rw [ite_eq_left hcond]
    have hnonneg : ∀ e' ∈ (Finset.univ : Finset (PairIdx x)), 0 ≤ pairInd x H e' σ := by
      intro e' _
      unfold pairInd
      split_ifs <;> norm_num
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ e)
    rw [hpair] at hle
    linarith

private lemma slotProb_nodup_moment {m : ℕ} (x : Fin m → ℕ) {H : ℕ}
    (hHN : H ≤ ∑ i, x i) (hH4 : 4 ≤ H)
    (hM2_pos : 0 < Fintype.card (PairIdx x)) :
    slotProb x {σ | ((slotPrefix σ H).map Prod.fst).Nodup} ≤
      2 / ((Fintype.card (PairIdx x) : ℝ) *
            ((H : ℝ) * ((H : ℝ) - 1) /
              (((∑ i, x i : ℕ) : ℝ) * (((∑ i, x i : ℕ) : ℝ) - 1)))) +
      4 * (Fintype.card (PairIdx x) : ℝ) * ((Finset.univ.sup x : ℕ) : ℝ) *
            ((H : ℝ) * ((H : ℝ) - 1) * ((H : ℝ) - 2) /
              (((∑ i, x i : ℕ) : ℝ) * (((∑ i, x i : ℕ) : ℝ) - 1) *
                (((∑ i, x i : ℕ) : ℝ) - 2))) /
        (((Fintype.card (PairIdx x) : ℝ) *
            ((H : ℝ) * ((H : ℝ) - 1) /
              (((∑ i, x i : ℕ) : ℝ) * (((∑ i, x i : ℕ) : ℝ) - 1)))) ^ 2) := by
  classical
  let N : ℕ := ∑ i, x i
  let M2R : ℝ := (Fintype.card (PairIdx x) : ℝ)
  let BR : ℝ := ((Finset.univ.sup x : ℕ) : ℝ)
  have hN4 : 4 ≤ N := le_trans hH4 hHN
  have hH4_real : (4 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH4
  have hN4_real : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
  have hHN_real : (H : ℝ) ≤ (N : ℝ) := by exact_mod_cast hHN
  let h2 : ℝ := (H : ℝ) * ((H : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))
  let h3 : ℝ := (H : ℝ) * ((H : ℝ) - 1) * ((H : ℝ) - 2) /
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))
  let h4 : ℝ := (H : ℝ) * ((H : ℝ) - 1) * ((H : ℝ) - 2) * ((H : ℝ) - 3) /
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) * ((N : ℝ) - 3))
  -- The second moments of the sampling.
  have hM2R_pos : 0 < M2R := by
    unfold M2R
    exact_mod_cast hM2_pos
  have h2_pos : 0 < h2 := by
    unfold h2
    apply div_pos
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  have h3_pos : 0 < h3 := by
    unfold h3
    apply div_pos
    · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have h2_nonneg : 0 ≤ h2 := le_of_lt h2_pos
  have h3_nonneg : 0 ≤ h3 := le_of_lt h3_pos
  have h4_le : h4 ≤ h2 ^ 2 := by
    unfold h4 h2
    exact h4_le_h2_sq_real hH4_real hN4_real hHN_real
  let I : SlotOrder x → ℝ := fun σ => ∑ e : PairIdx x, pairInd x H e σ
  have hAvgPair : ∀ e : PairIdx x, slotAvg x (pairInd x H e) = h2 := by
    intro e
    rw [slotAvg_pairInd x hHN e]
    exact ratio_desc_two (H := H) (N := N) (by omega) (by omega)
  have hIavg : slotAvg x I = M2R * h2 := by
    unfold I
    rw [slotAvg_sum x (Finset.univ : Finset (PairIdx x))]
    have hsum : (∑ e : PairIdx x, slotAvg x (pairInd x H e)) =
        ∑ e : PairIdx x, h2 := by
      apply Finset.sum_congr rfl
      intro e _
      exact hAvgPair e
    rw [hsum]
    simp [M2R, Finset.sum_const, nsmul_eq_mul]
  let μ : ℝ := M2R * h2
  have hIavg' : slotAvg x I = μ := hIavg
  have hμ_pos : 0 < μ := mul_pos hM2R_pos h2_pos
  have hProdAvg : ∀ e f : PairIdx x,
      slotAvg x (fun σ => pairInd x H e σ * pairInd x H f σ) =
        (H.descFactorial (pairSlots x e ∪ pairSlots x f).card : ℝ) /
          ((∑ i, x i).descFactorial (pairSlots x e ∪ pairSlots x f).card : ℝ) := by
    intro e f
    rw [pairInd_mul]
    let E : Set (SlotOrder x) :=
      {σ | ∀ s ∈ pairSlots x e ∪ pairSlots x f, (σ.symm s).val < H}
    have hfun : (fun σ => if ∀ s ∈ pairSlots x e ∪ pairSlots x f,
        (σ.symm s).val < H then (1 : ℝ) else 0) =
        fun σ => if σ ∈ E then (1 : ℝ) else 0 := by
      funext σ
      simp [E]
    have hsum : slotAvg x (fun σ => if σ ∈ E then (1 : ℝ) else 0) = slotProb x E := by
      rw [slotAvg, slotProb]
      have hcard : (∑ σ : SlotOrder x, (if σ ∈ E then (1 : ℝ) else 0)) =
          ((Finset.univ.filter fun σ : SlotOrder x => σ ∈ E).card : ℝ) := by
        rw [Finset.sum_boole]
      rw [hcard]
      congr 1
      rw [Nat.card_eq_fintype_card (α := {σ : SlotOrder x // σ ∈ E}), Fintype.card_subtype]
    have hE : slotProb x E =
        (H.descFactorial (pairSlots x e ∪ pairSlots x f).card : ℝ) /
          ((∑ i, x i).descFactorial (pairSlots x e ∪ pairSlots x f).card : ℝ) := by
      change slotProb x {σ | ∀ s ∈ pairSlots x e ∪ pairSlots x f,
        (σ.symm s).val < H} = _
      rw [slotProb_contains_finset x hHN]
    rw [hfun, hsum, hE]
  have hpoint : ∀ e f : PairIdx x,
      slotAvg x (fun σ => pairInd x H e σ * pairInd x H f σ) ≤
        (if sameUnderlying x e f then h2 else 0) +
        (if shareSlot x e f then h3 else 0) +
        (if ¬ shareSlot x e f then h2 ^ 2 else 0) := by
    intro e f
    rw [hProdAvg]
    by_cases hsame : sameUnderlying x e f
    · rw [card_union_of_sameUnderlying x hsame]
      have hr : (H.descFactorial 2 : ℝ) / ((∑ i, x i).descFactorial 2 : ℝ) = h2 := by
        exact ratio_desc_two (H := H) (N := N) (by omega) (by omega)
      rw [hr]
      have h2sqn : 0 ≤ h2 ^ 2 := by positivity
      by_cases hs : shareSlot x e f <;> simp [hsame, hs] <;> linarith
    · by_cases hs : shareSlot x e f
      · have hcard := card_union_of_share_not_same x hs hsame
        rw [hcard]
        have hr : (H.descFactorial 3 : ℝ) / ((∑ i, x i).descFactorial 3 : ℝ) = h3 := by
          exact ratio_desc_three (H := H) (N := N) (by omega) (by omega)
        rw [hr]
        simp [hsame, hs]
      · have hcard := card_union_of_not_share x hs
        rw [hcard]
        have hr : (H.descFactorial 4 : ℝ) / ((∑ i, x i).descFactorial 4 : ℝ) = h4 := by
          exact ratio_desc_four (H := H) (N := N) (by omega) (by omega)
        rw [hr]
        simp [hsame, hs]
        exact h4_le
  have hI_sq_avg : slotAvg x (fun σ => (I σ) ^ 2) =
      ∑ e : PairIdx x, ∑ f : PairIdx x,
        slotAvg x (fun σ => pairInd x H e σ * pairInd x H f σ) := by
    have hfun : (fun σ => (I σ) ^ 2) = fun σ => ∑ e : PairIdx x, ∑ f : PairIdx x,
        pairInd x H e σ * pairInd x H f σ := by
      funext σ
      unfold I
      rw [sq, Finset.sum_mul_sum]
    rw [hfun, slotAvg_sum x (Finset.univ : Finset (PairIdx x))]
    apply Finset.sum_congr rfl
    intro e _
    rw [slotAvg_sum x (Finset.univ : Finset (PairIdx x))]
  have hnotshare_card :
      (Finset.univ.filter fun q : PairIdx x × PairIdx x => ¬ shareSlot x q.1 q.2).card ≤
        Fintype.card (PairIdx x) * Fintype.card (PairIdx x) := by
    have hle := Finset.card_filter_le (Finset.univ : Finset (PairIdx x × PairIdx x))
      (fun q => ¬ shareSlot x q.1 q.2)
    simpa [Fintype.card_prod] using hle
  have hI2_bound : slotAvg x (fun σ => (I σ) ^ 2) ≤
      (2 * M2R) * h2 + (4 * M2R * BR) * h3 + (M2R * M2R) * h2 ^ 2 := by
    rw [hI_sq_avg]
    calc
      (∑ e : PairIdx x, ∑ f : PairIdx x,
          slotAvg x (fun σ => pairInd x H e σ * pairInd x H f σ))
          ≤ ∑ e : PairIdx x, ∑ f : PairIdx x,
              ((if sameUnderlying x e f then h2 else 0) +
               (if shareSlot x e f then h3 else 0) +
               (if ¬ shareSlot x e f then h2 ^ 2 else 0)) := by
            apply Finset.sum_le_sum
            intro e _
            apply Finset.sum_le_sum
            intro f _
            exact hpoint e f
      _ = (∑ q : PairIdx x × PairIdx x,
              ((if sameUnderlying x q.1 q.2 then h2 else 0) +
               (if shareSlot x q.1 q.2 then h3 else 0) +
               (if ¬ shareSlot x q.1 q.2 then h2 ^ 2 else 0))) := by
            rw [Fintype.sum_prod_type]
      _ = (∑ q : PairIdx x × PairIdx x,
              if sameUnderlying x q.1 q.2 then h2 else 0) +
          (∑ q : PairIdx x × PairIdx x,
              if shareSlot x q.1 q.2 then h3 else 0) +
          (∑ q : PairIdx x × PairIdx x,
              if ¬ shareSlot x q.1 q.2 then h2 ^ 2 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = ((Finset.univ.filter fun q : PairIdx x × PairIdx x =>
              sameUnderlying x q.1 q.2).card : ℝ) * h2 +
          ((Finset.univ.filter fun q : PairIdx x × PairIdx x =>
              shareSlot x q.1 q.2).card : ℝ) * h3 +
          ((Finset.univ.filter fun q : PairIdx x × PairIdx x =>
              ¬ shareSlot x q.1 q.2).card : ℝ) * h2 ^ 2 := by
            rw [sum_ite_const (p := fun q : PairIdx x × PairIdx x => sameUnderlying x q.1 q.2)
                (c := h2),
              sum_ite_const (p := fun q : PairIdx x × PairIdx x => shareSlot x q.1 q.2)
                (c := h3),
              sum_ite_const (p := fun q : PairIdx x × PairIdx x => ¬ shareSlot x q.1 q.2)
                (c := h2 ^ 2)]
      _ ≤ (2 * M2R) * h2 + (4 * M2R * BR) * h3 + (M2R * M2R) * h2 ^ 2 := by
            have hc1 : ((Finset.univ.filter fun q : PairIdx x × PairIdx x =>
                sameUnderlying x q.1 q.2).card : ℝ) ≤ 2 * M2R := by
              have h := card_sameUnderlying_le x
              change ((Finset.univ.filter fun q : PairIdx x × PairIdx x =>
                sameUnderlying x q.1 q.2).card : ℝ) ≤
                2 * (Fintype.card (PairIdx x) : ℝ)
              exact_mod_cast h
            have hc2 : ((Finset.univ.filter fun q : PairIdx x × PairIdx x =>
                shareSlot x q.1 q.2).card : ℝ) ≤ 4 * M2R * BR := by
              have h := card_share_le x
              change ((Finset.univ.filter fun q : PairIdx x × PairIdx x =>
                shareSlot x q.1 q.2).card : ℝ) ≤
                4 * (Fintype.card (PairIdx x) : ℝ) *
                  ((Finset.univ.sup x : ℕ) : ℝ)
              exact_mod_cast h
            have hc3 : ((Finset.univ.filter fun q : PairIdx x × PairIdx x =>
                ¬ shareSlot x q.1 q.2).card : ℝ) ≤ M2R * M2R := by
              have h := hnotshare_card
              change ((Finset.univ.filter fun q : PairIdx x × PairIdx x =>
                ¬ shareSlot x q.1 q.2).card : ℝ) ≤
                (Fintype.card (PairIdx x) : ℝ) * (Fintype.card (PairIdx x) : ℝ)
              exact_mod_cast h
            have t1 := mul_le_mul_of_nonneg_right hc1 h2_nonneg
            have t2 := mul_le_mul_of_nonneg_right hc2 h3_nonneg
            have t3 := mul_le_mul_of_nonneg_right hc3 (by positivity : 0 ≤ h2 ^ 2)
            linarith
  -- Chebyshev's inequality for the number of repeated parents.
  have hDI : ∀ σ : SlotOrder x,
      (((slotPrefix σ H).map Prod.fst).Nodup ↔ I σ = 0) := by
    intro σ
    exact nodup_iff_pairInd_sum_zero x hHN σ
  have hprob_eq : slotProb x {σ | ((slotPrefix σ H).map Prod.fst).Nodup} =
      slotAvg x (fun σ => if ((slotPrefix σ H).map Prod.fst).Nodup then (1 : ℝ) else 0) := by
    let P : SlotOrder x → Prop := fun σ => ((slotPrefix σ H).map Prod.fst).Nodup
    let E : Set (SlotOrder x) := {σ | P σ}
    have h : slotAvg x (fun σ => if σ ∈ E then (1 : ℝ) else 0) = slotProb x E := by
      rw [slotAvg, slotProb]
      have hcard : (∑ σ : SlotOrder x, (if σ ∈ E then (1 : ℝ) else 0)) =
          ((Finset.univ.filter fun σ : SlotOrder x => σ ∈ E).card : ℝ) := by
        rw [Finset.sum_boole]
      rw [hcard]
      congr 1
      rw [Nat.card_eq_fintype_card (α := {σ : SlotOrder x // σ ∈ E}), Fintype.card_subtype]
    have hPfun : (fun σ => if P σ then (1 : ℝ) else 0) =
        fun σ => if σ ∈ E then (1 : ℝ) else 0 := by
      funext σ; simp [E]
    simpa [P, E, hPfun] using h.symm
  have hcheb_point : ∀ σ : SlotOrder x,
      (if ((slotPrefix σ H).map Prod.fst).Nodup then (1 : ℝ) else 0) ≤
        (I σ - μ) ^ 2 / μ ^ 2 := by
    intro σ
    by_cases hD : ((slotPrefix σ H).map Prod.fst).Nodup
    · rw [ite_eq_left hD]
      have hI0 : I σ = 0 := (hDI σ).mp hD
      rw [hI0]
      have hcalc : (0 - μ) ^ 2 / μ ^ 2 = 1 := by
        field_simp [ne_of_gt hμ_pos]
        ring
      rw [hcalc]
    · rw [ite_eq_right hD]
      exact div_nonneg (sq_nonneg _) (by positivity : 0 ≤ μ ^ 2)
  have hprob_le : slotProb x {σ | ((slotPrefix σ H).map Prod.fst).Nodup} ≤
      (slotAvg x (fun σ => (I σ) ^ 2) - μ ^ 2) / μ ^ 2 := by
    rw [hprob_eq]
    have hle := slotAvg_le x hcheb_point
    calc
      slotAvg x (fun σ => if ((slotPrefix σ H).map Prod.fst).Nodup then (1 : ℝ) else 0)
          ≤ slotAvg x (fun σ => (I σ - μ) ^ 2 / μ ^ 2) := hle
      _ = slotAvg x (fun σ => (1 / μ ^ 2) * (I σ - μ) ^ 2) := by
            congr 1
            funext σ
            ring
      _ = (1 / μ ^ 2) * slotAvg x (fun σ => (I σ - μ) ^ 2) :=
            slotAvg_smul x (1 / μ ^ 2) _
      _ = (slotAvg x (fun σ => (I σ) ^ 2) - μ ^ 2) / μ ^ 2 := by
            have hexp : (fun σ => (I σ - μ) ^ 2) =
                fun σ => ((I σ) ^ 2 + (-(2 * μ)) * I σ) + μ ^ 2 := by
              funext σ
              ring
            rw [hexp, slotAvg_add, slotAvg_add, slotAvg_smul, slotAvg_const, hIavg']
            field_simp [ne_of_gt hμ_pos]
            ring
  have hVar_bound : slotAvg x (fun σ => (I σ) ^ 2) - μ ^ 2 ≤
      2 * μ + 4 * M2R * BR * h3 := by
    have hI2 := hI2_bound
    have h2mu : 2 * μ = (2 * M2R) * h2 := by unfold μ; ring
    have hmu2 : μ ^ 2 = (M2R * M2R) * h2 ^ 2 := by unfold μ; ring
    nlinarith [hI2, h2mu, hmu2]
  have hprob_le2 : slotProb x {σ | ((slotPrefix σ H).map Prod.fst).Nodup} ≤
      2 / μ + 4 * M2R * BR * h3 / μ ^ 2 := by
    calc
      slotProb x {σ | ((slotPrefix σ H).map Prod.fst).Nodup}
          ≤ (slotAvg x (fun σ => (I σ) ^ 2) - μ ^ 2) / μ ^ 2 := hprob_le
      _ ≤ (2 * μ + 4 * M2R * BR * h3) / μ ^ 2 := by
            apply div_le_div_of_nonneg_right hVar_bound (by positivity : 0 ≤ μ ^ 2)
      _ = 2 / μ + 4 * M2R * BR * h3 / μ ^ 2 := by
            field_simp [ne_of_gt hμ_pos]
  exact hprob_le2

/-- If the sum of `k (k - 1)` is of order `r ^ 2`, a large multiple of `m / r` slots has two slots with the
same parent with high probability. -/
theorem slotProb_nodup_le {c C η : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hη : 0 < η) :
    ∃ A R : ℝ, 0 < A ∧ 1 ≤ R ∧ ∀ (m : ℕ) (x : Fin m → ℕ) (r : ℝ) (H : ℕ), R ≤ r →
      (∑ i, x i) + 1 = m →
      c * r ^ 2 ≤ smallDegreeEnergy (Finset.univ.sup x) x →
      smallDegreeEnergy (Finset.univ.sup x) x ≤ C * r ^ 2 →
      A * m / r ≤ H → H ≤ ∑ i, x i →
      slotProb x {σ | ((slotPrefix σ H).map Prod.fst).Nodup} ≤ η := by
  classical
  let KB : ℝ := Real.sqrt C + 1
  let A : ℝ := max (4 / Real.sqrt c)
    (max (Real.sqrt (8 / (c * η))) (128 * KB * C / (c ^ 2 * η)))
  let R : ℝ := max 1 (4 / Real.sqrt c)
  have hsqrtc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hCpos : 0 < C := lt_of_lt_of_le hc hcC
  have hA4 : 4 / Real.sqrt c ≤ A := le_max_left _ _
  have hAmid : max (Real.sqrt (8 / (c * η))) (128 * KB * C / (c ^ 2 * η)) ≤ A :=
    le_max_right _ _
  have hAsqrt : Real.sqrt (8 / (c * η)) ≤ A :=
    le_trans (le_max_left _ _) hAmid
  have hAbig : 128 * KB * C / (c ^ 2 * η) ≤ A :=
    le_trans (le_max_right _ _) hAmid
  have hApos : 0 < A :=
    lt_of_lt_of_le (div_pos (by norm_num) hsqrtc_pos) hA4
  refine ⟨A, R, hApos, le_max_left _ _, ?_⟩
  intro m x r H hRr hx hcE hCE hAr hHN
  let N : ℕ := ∑ i, x i
  let B : ℕ := Finset.univ.sup x
  let M2 : ℕ := Fintype.card (PairIdx x)
  let M2R : ℝ := (M2 : ℝ)
  let BR : ℝ := (B : ℝ)
  have hNm : N + 1 = m := hx
  have hRge : 1 ≤ R := le_max_left _ _
  have hRbig : 4 / Real.sqrt c ≤ R := le_max_right _ _
  have hrge1 : 1 ≤ r := le_trans hRge hRr
  have hrpos : 0 < r := by linarith
  have hsqrtc_nonneg : 0 ≤ Real.sqrt c := le_of_lt hsqrtc_pos
  have hM2_eq : M2R = smallDegreeEnergy B x := by
    unfold M2R M2
    rw [pairIdx_card_cast]
    exact (smallDegreeEnergy_sup x).symm
  have hcM2 : c * r ^ 2 ≤ M2R := by
    rw [hM2_eq]
    exact hcE
  have hM2_le : M2R ≤ C * r ^ 2 := by
    rw [hM2_eq]
    exact hCE
  have hM2R_pos : 0 < M2R := by
    have hpos : 0 < c * r ^ 2 := mul_pos hc (pow_pos hrpos 2)
    exact lt_of_lt_of_le hpos hcM2
  -- Geometric lower bounds on N and H.
  have hS2_le_N2 : smallDegreeEnergy B x ≤ (N : ℝ) ^ 2 := smallDegreeEnergy_le_sq x
  have hcr_le_N2 : c * r ^ 2 ≤ (N : ℝ) ^ 2 := le_trans hcE hS2_le_N2
  have hNnonneg : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNr : Real.sqrt c * r ≤ (N : ℝ) := by
    have hs : Real.sqrt (c * r ^ 2) ≤ (N : ℝ) :=
      (Real.sqrt_le_iff).mpr ⟨hNnonneg, hcr_le_N2⟩
    rwa [Real.sqrt_mul (le_of_lt hc), Real.sqrt_sq (le_of_lt hrpos)] at hs
  have hRpos : 0 < R := by linarith
  have hN4_real : (4 : ℝ) ≤ (N : ℝ) := by
    calc
      (4 : ℝ) = Real.sqrt c * (4 / Real.sqrt c) := by
        field_simp [ne_of_gt hsqrtc_pos]
      _ ≤ Real.sqrt c * R := mul_le_mul_of_nonneg_left hRbig hsqrtc_nonneg
      _ ≤ Real.sqrt c * r := mul_le_mul_of_nonneg_left hRr hsqrtc_nonneg
      _ ≤ (N : ℝ) := hNr
  have hN4 : 4 ≤ N := by exact_mod_cast hN4_real
  have hNpos_real : 0 < (N : ℝ) := by linarith
  have hmN : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : N ≤ m)
  have hmr : Real.sqrt c ≤ (m : ℝ) / r := by
    have hNdiv : Real.sqrt c ≤ (N : ℝ) / r := by
      rw [le_div_iff₀ hrpos]
      exact hNr
    exact le_trans hNdiv (div_le_div_of_nonneg_right hmN (le_of_lt hrpos))
  have hH4_real : (4 : ℝ) ≤ (H : ℝ) := by
    calc
      (4 : ℝ) = (4 / Real.sqrt c) * Real.sqrt c := by
        field_simp [ne_of_gt hsqrtc_pos]
      _ ≤ A * ((m : ℝ) / r) :=
        mul_le_mul hA4 hmr hsqrtc_nonneg (le_of_lt hApos)
      _ = A * (m : ℝ) / r := by ring
      _ ≤ (H : ℝ) := hAr
  have hH4 : 4 ≤ H := by exact_mod_cast hH4_real
  have hHN_real : (H : ℝ) ≤ (N : ℝ) := by exact_mod_cast hHN
  let t : ℝ := (H : ℝ) / (N : ℝ)
  have ht_pos : 0 < t := div_pos (by linarith) hNpos_real
  have ht_le_one : t ≤ 1 := by
    rw [show t = (H : ℝ) / (N : ℝ) from rfl, div_le_one hNpos_real]
    exact hHN_real
  have ht_ge : A / r ≤ t := by
    have hfrac : (1 : ℝ) ≤ (m : ℝ) / (N : ℝ) := by
      rw [le_div_iff₀ hNpos_real]; linarith
    have hAr_nonneg : 0 ≤ A / r := div_nonneg (le_of_lt hApos) (le_of_lt hrpos)
    have hstep1 : A / r ≤ (A * (m : ℝ) / r) / (N : ℝ) := by
      calc
        A / r = (A / r) * 1 := by ring
        _ ≤ (A / r) * ((m : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hfrac hAr_nonneg
        _ = (A * (m : ℝ) / r) / (N : ℝ) := by field_simp
    have hstep2 : (A * (m : ℝ) / r) / (N : ℝ) ≤ (H : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hAr (le_of_lt hNpos_real)
    exact le_trans hstep1 hstep2
  have hrt : A ≤ r * t := by
    have h := (div_le_iff₀ hrpos).mp ht_ge
    simpa [mul_comm] using h
  -- The maximum degree is bounded.
  have hmpos_nat : 0 < m := by omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hmpos_nat⟩⟩
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_sup (s := Finset.univ) hne (f := x)
  have hBval : B = x i0 := hi0
  have hBterm : (B : ℝ) * ((B : ℝ) - 1) ≤ smallDegreeEnergy B x := by
    have hnonneg_terms : ∀ j ∈ Finset.univ.filter (fun j : Fin m => x j ≤ B),
        0 ≤ (x j : ℝ) * ((x j : ℝ) - 1) := by
      intro j hj
      have hxle : x j ≤ B := (Finset.mem_filter.mp hj).2
      by_cases h0 : x j = 0
      · simp [h0]
      · have hpos : (1 : ℝ) ≤ (x j : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hpos)
    have hi0mem : i0 ∈ Finset.univ.filter (fun j : Fin m => x j ≤ B) := by
      simp [hBval]
    have hsingle := Finset.single_le_sum hnonneg_terms hi0mem
    rw [hBval] at hsingle
    rw [hBval]
    simpa [smallDegreeEnergy] using hsingle
  have hBterm_le : (B : ℝ) * ((B : ℝ) - 1) ≤ C * r ^ 2 :=
    le_trans hBterm (by simpa [B] using hCE)
  have hKB_nonneg : 0 ≤ KB := by unfold KB; linarith [Real.sqrt_nonneg C]
  have hBbound : (B : ℝ) ≤ KB * r := by
    by_cases hBsmall : B ≤ 1
    · have hBle1 : (B : ℝ) ≤ 1 := by exact_mod_cast hBsmall
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrge1
      have hKB1 : 1 ≤ KB := by unfold KB; linarith [Real.sqrt_nonneg C]
      calc
        (B : ℝ) ≤ 1 := hBle1
        _ ≤ r := hr1
        _ ≤ KB * r := by
          have h := mul_le_mul_of_nonneg_right hKB1 (by linarith : (0 : ℝ) ≤ r)
          rwa [one_mul] at h
    · have hBge2 : 2 ≤ B := by omega
      have hBcast : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBge2
      have hB1 : (1 : ℝ) ≤ (B : ℝ) := by linarith
      have hBeq : ((B : ℝ) - 1) ^ 2 ≤ C * r ^ 2 := by
        have hsq : ((B : ℝ) - 1) ^ 2 ≤ (B : ℝ) * ((B : ℝ) - 1) := by
          have hdiff : (B : ℝ) * ((B : ℝ) - 1) - ((B : ℝ) - 1) ^ 2 = (B : ℝ) - 1 := by
            ring
          have hnn : 0 ≤ (B : ℝ) - 1 := sub_nonneg.mpr hB1
          exact sub_nonneg.mp (by rw [hdiff]; exact hnn)
        exact le_trans hsq hBterm_le
      have hle_sqrt : (B : ℝ) - 1 ≤ Real.sqrt (C * r ^ 2) :=
        (Real.le_sqrt (sub_nonneg.mpr hB1) (by positivity)).mpr hBeq
      have hsqrt : Real.sqrt (C * r ^ 2) = Real.sqrt C * r := by
        rw [Real.sqrt_mul (le_of_lt hCpos), Real.sqrt_sq (le_of_lt hrpos)]
      have hBle : (B : ℝ) ≤ Real.sqrt C * r + 1 := by
        have := add_le_add_right hle_sqrt 1
        rw [hsqrt] at this
        linarith [this]
      have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hrge1
      have hKBdef : KB = Real.sqrt C + 1 := rfl
      rw [hKBdef]
      calc
        (B : ℝ) ≤ Real.sqrt C * r + 1 := hBle
        _ ≤ Real.sqrt C * r + r := by linarith
        _ = (Real.sqrt C + 1) * r := by ring
  -- The moment bound for the number of repeated parents.
  let h2 : ℝ := (H : ℝ) * ((H : ℝ) - 1) / ((N : ℝ) * ((N : ℝ) - 1))
  let h3 : ℝ := (H : ℝ) * ((H : ℝ) - 1) * ((H : ℝ) - 2) /
    ((N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2))
  let μ : ℝ := M2R * h2
  have h2_pos : 0 < h2 := by
    unfold h2
    apply div_pos
    · exact mul_pos (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  have h3_pos : 0 < h3 := by
    unfold h3
    apply div_pos
    · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    · exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hμ_pos : 0 < μ := mul_pos hM2R_pos h2_pos
  have h2_nonneg : 0 ≤ h2 := le_of_lt h2_pos
  have h3_nonneg : 0 ≤ h3 := le_of_lt h3_pos
  have h2_ge : (H : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) ≤ h2 := by
    unfold h2
    exact h2_lower_real (by linarith) hHN_real
  have h3_le : h3 ≤ 4 * t ^ 3 := by
    unfold h3 t
    exact h3_upper_real hH4_real hN4_real
  have hM2_pos_N : 0 < Fintype.card (PairIdx x) := by
    have hM2pos : 0 < M2 := by
      by_contra h
      have h0 : M2 = 0 := by omega
      simp [M2R, h0] at hM2R_pos
    exact hM2pos
  have hmoment := slotProb_nodup_moment x hHN hH4 hM2_pos_N
  have hprob_le2 : slotProb x {σ | ((slotPrefix σ H).map Prod.fst).Nodup} ≤
      2 / μ + 4 * M2R * BR * h3 / μ ^ 2 := hmoment
  -- The lower bound on the mean and the final arithmetic.
  have hμ_lower1 : c * r ^ 2 * t ^ 2 / 2 ≤ μ := by
    have h2ge := h2_ge
    calc
      c * r ^ 2 * t ^ 2 / 2 = (c * r ^ 2) * ((H : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) := by
        unfold t
        field_simp [ne_of_gt hNpos_real]
      _ ≤ (c * r ^ 2) * h2 :=
        mul_le_mul_of_nonneg_left h2ge (by positivity)
      _ ≤ M2R * h2 := mul_le_mul_of_nonneg_right hcM2 h2_nonneg
      _ = μ := rfl
  have hrt_sq : A ^ 2 ≤ (r * t) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hApos) hrt 2
  have hμ_lower2 : c * A ^ 2 / 2 ≤ μ := by
    calc
      c * A ^ 2 / 2 = (c / 2) * A ^ 2 := by ring
      _ ≤ (c / 2) * (r * t) ^ 2 :=
        mul_le_mul_of_nonneg_left hrt_sq (by positivity)
      _ = c * r ^ 2 * t ^ 2 / 2 := by ring
      _ ≤ μ := hμ_lower1
  have h2_over_mu : 2 / μ ≤ 4 / (c * A ^ 2) := by
    have hdenpos : 0 < c * A ^ 2 / 2 :=
      div_pos (mul_pos hc (pow_pos hApos 2)) (by norm_num)
    calc
      2 / μ ≤ 2 / (c * A ^ 2 / 2) :=
        div_le_div_of_nonneg_left (by norm_num) hdenpos hμ_lower2
      _ = 4 / (c * A ^ 2) := by
        field_simp [ne_of_gt hc, ne_of_gt hApos]
        norm_num
  have hnum_bound : 4 * M2R * BR * h3 ≤ 16 * C * KB * r ^ 3 * t ^ 3 := by
    have hMB : M2R * BR ≤ (C * r ^ 2) * (KB * r) := by
      exact mul_le_mul hM2_le hBbound (Nat.cast_nonneg _) (by positivity)
    have hstep1 : 4 * (M2R * BR) ≤ 4 * ((C * r ^ 2) * (KB * r)) := by
      have := mul_le_mul_of_nonneg_left hMB (by norm_num : (0 : ℝ) ≤ 4)
      linarith
    have hstep2 := mul_le_mul hstep1 h3_le h3_nonneg (by positivity)
    calc
      4 * M2R * BR * h3 = 4 * (M2R * BR) * h3 := by ring
      _ ≤ 4 * ((C * r ^ 2) * (KB * r)) * (4 * t ^ 3) := hstep2
      _ = 16 * C * KB * r ^ 3 * t ^ 3 := by ring
  have hμ2_lower : (c * r ^ 2 * t ^ 2 / 2) ^ 2 ≤ μ ^ 2 := by
    have hbase_nonneg : 0 ≤ c * r ^ 2 * t ^ 2 / 2 := by positivity
    have h := mul_le_mul hμ_lower1 hμ_lower1 hbase_nonneg (le_of_lt hμ_pos)
    simpa [pow_two] using h
  have hsecond : 4 * M2R * BR * h3 / μ ^ 2 ≤ 64 * C * KB / (c ^ 2 * A) := by
    have hdenpos : 0 < (c * r ^ 2 * t ^ 2 / 2) ^ 2 := by positivity
    have h1 : 4 * M2R * BR * h3 / μ ^ 2 ≤
        (16 * C * KB * r ^ 3 * t ^ 3) / μ ^ 2 :=
      div_le_div_of_nonneg_right hnum_bound (by positivity : 0 ≤ μ ^ 2)
    have h2step : (16 * C * KB * r ^ 3 * t ^ 3) / μ ^ 2 ≤
        (16 * C * KB * r ^ 3 * t ^ 3) / (c * r ^ 2 * t ^ 2 / 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) hdenpos hμ2_lower
    have hsimp : (16 * C * KB * r ^ 3 * t ^ 3) / (c * r ^ 2 * t ^ 2 / 2) ^ 2 =
        64 * C * KB / (c ^ 2 * (r * t)) := by
      field_simp [ne_of_gt hc, ne_of_gt hrpos, ne_of_gt ht_pos]
      ring
    have hdiv : 64 * C * KB / (c ^ 2 * (r * t)) ≤ 64 * C * KB / (c ^ 2 * A) := by
      have hdenorder : c ^ 2 * A ≤ c ^ 2 * (r * t) :=
        mul_le_mul_of_nonneg_left hrt (sq_nonneg c)
      exact div_le_div_of_nonneg_left (by positivity)
        (mul_pos (pow_pos hc 2) hApos) hdenorder
    exact le_trans h1 (le_trans h2step (le_trans (le_of_eq hsimp) hdiv))
  have hA_sq : 8 / (c * η) ≤ A ^ 2 := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (8 / (c * η)) := Real.sqrt_nonneg _
    have hsq := (sq_le_sq₀ hsqrt_nonneg (le_of_lt hApos)).mpr hAsqrt
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hterm1 : 4 / (c * A ^ 2) ≤ η / 2 := by
    have hdenpos : 0 < c * A ^ 2 := mul_pos hc (pow_pos hApos 2)
    rw [div_le_iff₀ hdenpos]
    have hmul := (div_le_iff₀ (by positivity : 0 < c * η)).mp hA_sq
    have hprod : (η / 2) * (c * A ^ 2) = (A ^ 2 * (c * η)) / 2 := by ring
    rw [hprod]
    linarith
  have hterm2 : 64 * C * KB / (c ^ 2 * A) ≤ η / 2 := by
    have hdenpos : 0 < c ^ 2 * A := mul_pos (pow_pos hc 2) hApos
    rw [div_le_iff₀ hdenpos]
    have hmul := (div_le_iff₀ (by positivity : 0 < c ^ 2 * η)).mp hAbig
    have hprod : (η / 2) * (c ^ 2 * A) = (A * (c ^ 2 * η)) / 2 := by ring
    rw [hprod]
    linarith [hmul]
  have hfinal : 2 / μ + 4 * M2R * BR * h3 / μ ^ 2 ≤ η := by
    linarith [h2_over_mu, hsecond, hterm1, hterm2]
  exact le_trans hprob_le2 hfinal

/-- The number of records is at most a large multiple of `m / r` with high probability. -/
theorem measure_lt_length_slotRecords_le {c C η : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hη : 0 < η) :
    ∃ A R : ℝ, 0 < A ∧ 1 ≤ R ∧ ∀ (m : ℕ) (x : Fin m → ℕ) (r : ℝ), R ≤ r →
      (∑ i, x i) + 1 = m →
      c * r ^ 2 ≤ smallDegreeEnergy (Finset.univ.sup x) x →
      smallDegreeEnergy (Finset.univ.sup x) x ≤ C * r ^ 2 →
      (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
        {p | A * m / r + 1 < (slotRecords x 0 (List.ofFn p)).length} ≤ η := by
  obtain ⟨A, R, hA, hR, hbound⟩ :=
    slotProb_nodup_le (c := c) (C := C) (η := η / 2) hc hcC (half_pos hη)
  refine ⟨A, R, hA, hR, ?_⟩
  intro m x r hRr hx hcE hCE
  let N : ℕ := ∑ i, x i
  have hN : N + 1 = m := hx
  let H : ℕ := Nat.floor (A * (m : ℝ) / r) + 2
  by_cases hHN : H ≤ N
  · have hHpos : 1 ≤ H := by omega
    have hHm : H ≤ ∑ i, x i := hHN
    have hAlr : A * (m : ℝ) / r ≤ (H : ℝ) := by
      have hlt : A * (m : ℝ) / r < (Nat.floor (A * (m : ℝ) / r) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hHcast : (H : ℝ) = (Nat.floor (A * (m : ℝ) / r) : ℝ) + 2 := by
        simp [H]
      rw [hHcast]
      linarith
    have hsub : {p : Equiv.Perm (Fin m) |
        A * (m : ℝ) / r + 1 < ((slotRecords x 0 (List.ofFn p)).length : ℝ)} ⊆
        {p | H ≤ (slotRecords x 0 (List.ofFn p)).length} := by
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp ⊢
      have hfl : (Nat.floor (A * (m : ℝ) / r) : ℝ) + 1 <
          ((slotRecords x 0 (List.ofFn p)).length : ℝ) := by
        have hrpos : 0 < r := by linarith
        have hnonneg : 0 ≤ A * (m : ℝ) / r :=
          div_nonneg (mul_nonneg (le_of_lt hA) (Nat.cast_nonneg m)) (le_of_lt hrpos)
        have hle : (Nat.floor (A * (m : ℝ) / r) : ℝ) ≤ A * (m : ℝ) / r :=
          Nat.floor_le hnonneg
        linarith
      have hnat : Nat.floor (A * (m : ℝ) / r) + 1 <
          (slotRecords x 0 (List.ofFn p)).length := by
        exact_mod_cast hfl
      have hHle : H = Nat.floor (A * (m : ℝ) / r) + 2 := rfl
      omega
    have hmono : (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
          {p : Equiv.Perm (Fin m) |
            A * (m : ℝ) / r + 1 < ((slotRecords x 0 (List.ofFn p)).length : ℝ)} ≤
        (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
          {p | H ≤ (slotRecords x 0 (List.ofFn p)).length} :=
      measureReal_mono hsub (by finiteness)
    calc
      (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
          {p : Equiv.Perm (Fin m) |
            A * (m : ℝ) / r + 1 < ((slotRecords x 0 (List.ofFn p)).length : ℝ)}
          ≤ (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
              {p | H ≤ (slotRecords x 0 (List.ofFn p)).length} := hmono
      _ ≤ 2 * slotProb x {σ | ((slotPrefix σ H).map Prod.fst).Nodup} :=
            measure_le_length_slotRecords_le x hx hHpos hHm
      _ ≤ 2 * (η / 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact hbound m x r H hRr hx hcE hCE hAlr (by exact hHm)
      _ = η := by ring
  · have hempty : {p : Equiv.Perm (Fin m) |
        A * (m : ℝ) / r + 1 < ((slotRecords x 0 (List.ofFn p)).length : ℝ)} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hp
      have hlen : (slotRecords x 0 (List.ofFn p)).length ≤ N :=
        (length_slotRecords_le x p).2
      have hfl : (Nat.floor (A * (m : ℝ) / r) : ℝ) + 1 <
          ((slotRecords x 0 (List.ofFn p)).length : ℝ) := by
        have hrpos : 0 < r := by linarith
        have hnonneg : 0 ≤ A * (m : ℝ) / r :=
          div_nonneg (mul_nonneg (le_of_lt hA) (Nat.cast_nonneg m)) (le_of_lt hrpos)
        have hle : (Nat.floor (A * (m : ℝ) / r) : ℝ) ≤ A * (m : ℝ) / r :=
          Nat.floor_le hnonneg
        linarith
      have hnat : Nat.floor (A * (m : ℝ) / r) + 1 <
          (slotRecords x 0 (List.ofFn p)).length := by
        exact_mod_cast hfl
      have : H ≤ N := by omega
      exact hHN this
    rw [hempty]
    simp
    exact le_of_lt hη

end LevyMaps
