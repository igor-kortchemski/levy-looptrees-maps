module

public import LevyMaps.Proofs.Theorem12.RecordRanks
public import LevyMaps.Proofs.Theorem12.UniformRanks
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.BigOperators

/-!
# Costs of the small degrees at the records of a uniform arrangement

For a uniform arrangement of degrees with sum one less than their number, the costs of the overshoots at
the records of degree at most `B` are, on every window of records simultaneously, close to one third
(variance) and one half (distance) of the overshoots.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory

/-- The degrees and overshoots at the records of the arrangement `p` of the degrees `x`. -/
def arrangedRecords {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : List (ℕ × ℕ) :=
  recordRanks 0 (List.ofFn fun i => x (p i))

/-- The total excess `∑ (k - 1)` of the degrees at the records. -/
def recordExcess (l : List (ℕ × ℕ)) : ℝ := (l.map fun q => (q.1 : ℝ) - 1).sum

/-- The variance cost of an overshoot minus one third of the overshoot. -/
def varianceError (q : ℕ × ℕ) : ℝ := (q.2 : ℝ) * (q.1 - q.2) / (q.1 + 1) - (q.2 : ℝ) / 3

/-- The distance cost of an overshoot minus one half of the overshoot and the bias of the degree. -/
def distanceError (q : ℕ × ℕ) : ℝ := min (q.2 : ℝ) (q.1 - q.2) - (q.2 : ℝ) / 2 - distanceBias q.1

/-- The sum of `c` over the records of degree at most `B` with index in `[a, b)`. -/
def windowSum (B : ℕ) (c : ℕ × ℕ → ℝ) (l : List (ℕ × ℕ)) (a b : ℕ) : ℝ :=
  ((((l.take b).drop a).filter fun q => q.1 ≤ B).map c).sum


private lemma ofFn_injective {α : Type*} {n : ℕ} {f g : Fin n → α}
    (h : List.ofFn f = List.ofFn g) : f = g := by
  funext i
  have h' := congrArg (fun l : List α => l[(i : ℕ)]?) h
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte] at h'
  simpa using Option.some.inj h'

private def liftSuccPerm {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun i := Fin.cases 0 (fun j => Fin.succ (σ j)) i
  invFun i := Fin.cases 0 (fun j => Fin.succ (σ.symm j)) i
  left_inv i := Fin.cases (by simp) (fun j => by simp) i
  right_inv i := Fin.cases (by simp) (fun j => by simp) i

private lemma ofFn_comp_liftSuccPerm {α : Type*} {m : ℕ} (f : Fin (m + 1) → α)
    (σ : Equiv.Perm (Fin m)) :
    List.ofFn (fun i => f (liftSuccPerm σ i)) =
      f 0 :: List.ofFn (fun i : Fin m => f (Fin.succ (σ i))) := by
  rw [List.ofFn_succ]
  simp only [liftSuccPerm, Equiv.coe_fn_mk, Fin.cases_zero, Fin.cases_succ]

private lemma ofFn_comp_swap_zero_one {α : Type*} {m : ℕ} (f : Fin (m + 2) → α) :
    List.ofFn (fun i => f (Equiv.swap (0 : Fin (m + 2)) 1 i)) =
      f 1 :: f 0 :: List.ofFn (fun i : Fin m => f (Fin.succ (Fin.succ i))) := by
  rw [List.ofFn_succ, List.ofFn_succ]
  simp [Equiv.swap_apply_def, Fin.ext_iff]

private lemma exists_perm_ofFn_of_perm {α : Type*} :
    ∀ {l₁ l₂ : List α}, List.Perm l₁ l₂ → ∀ {k : ℕ} (f : Fin k → α),
      l₁ = List.ofFn f → ∃ σ : Equiv.Perm (Fin k), l₂ = List.ofFn (fun i => f (σ i)) := by
  intro l₁ l₂ h
  induction h with
  | nil =>
      intro k f hf
      have hk : k = 0 := by
        have := congrArg List.length hf
        simp at this
        omega
      subst k
      exact ⟨1, by simp⟩
  | cons x htail ih =>
      intro k f hf
      cases k with
      | zero => simp at hf
      | succ m =>
          rw [List.ofFn_succ] at hf
          injection hf with hx htail_eq
          obtain ⟨σ, hσ⟩ := ih (fun i : Fin m => f (Fin.succ i)) htail_eq
          refine ⟨liftSuccPerm σ, ?_⟩
          rw [ofFn_comp_liftSuccPerm (f := f) σ, hx, hσ]
  | swap x y l =>
      intro k f hf
      cases k with
      | zero => simp at hf
      | succ k₁ =>
          cases k₁ with
          | zero => simp at hf
          | succ m =>
              rw [List.ofFn_succ, List.ofFn_succ] at hf
              injection hf with hy hrest
              injection hrest with hx htail_eq
              refine ⟨Equiv.swap (0 : Fin (m + 2)) 1, ?_⟩
              rw [ofFn_comp_swap_zero_one (f := f), htail_eq, hy, hx]
              simp
  | trans h₁ h₂ ih₁ ih₂ =>
      intro k f hf
      obtain ⟨σ₁, hσ₁⟩ := ih₁ f hf
      obtain ⟨σ₂, hσ₂⟩ := ih₂ (fun i => f (σ₁ i)) hσ₁
      refine ⟨σ₁ * σ₂, ?_⟩
      rw [hσ₂]
      simp [Equiv.Perm.mul_apply]

private def permList {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) : List ℕ :=
  List.ofFn fun i => x (p i)

private lemma permList_multiset {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    ((permList x p : List ℕ) : Multiset ℕ) = (List.ofFn x : Multiset ℕ) := by
  apply Multiset.coe_eq_coe.mpr
  simpa [permList, Function.comp_def] using Equiv.Perm.ofFn_comp_perm p x

private lemma exists_permList_eq_of_multiset_eq {n : ℕ} (x : Fin n → ℕ) {y : List ℕ}
    (hy : (y : Multiset ℕ) = (List.ofFn x : Multiset ℕ)) :
    ∃ p : Equiv.Perm (Fin n), permList x p = y := by
  have hperm : List.Perm (List.ofFn x) y := Multiset.coe_eq_coe.mp hy.symm
  obtain ⟨p, hp⟩ := exists_perm_ofFn_of_perm (l₁ := List.ofFn x) (l₂ := y) hperm x rfl
  exact ⟨p, by simpa [permList] using hp.symm⟩

private lemma permFibre_card_eq {n : ℕ} (x : Fin n → ℕ) {y z : List ℕ}
    (hy : (y : Multiset ℕ) = (List.ofFn x : Multiset ℕ))
    (hz : (z : Multiset ℕ) = (List.ofFn x : Multiset ℕ)) :
    Nat.card {p : Equiv.Perm (Fin n) // permList x p = y} =
      Nat.card {p : Equiv.Perm (Fin n) // permList x p = z} := by
  classical
  have hylen : y.length = n := by
    have hc := congrArg Multiset.card hy
    simpa using hc
  have hyz : List.Perm y z := by
    apply Multiset.coe_eq_coe.mp
    rw [hy, hz]
  let fy : Fin n → ℕ := fun i => y.get (Fin.cast hylen.symm i)
  have hfy : List.ofFn fy = y := by
    have := List.ofFn_congr hylen (List.get y)
    simpa [fy] using this.symm
  obtain ⟨σ, hσ⟩ := exists_perm_ofFn_of_perm (l₁ := y) (l₂ := z) hyz fy hfy.symm
  have hσ' : z = List.ofFn (fy ∘ σ) := by simpa [Function.comp_def] using hσ
  let e : Equiv.Perm (Equiv.Perm (Fin n)) := Equiv.mulRight σ
  have hiff : ∀ p : Equiv.Perm (Fin n),
      (permList x p = y) ↔ (permList x (e p) = z) := by
    intro p
    constructor
    · intro hp
      have hfp : (fun i => x (p i)) = fy := by
        apply ofFn_injective
        rw [show List.ofFn (fun i => x (p i)) = y from hp, hfy]
      calc
        permList x (e p) = List.ofFn (fun i => x (p (σ i))) := by
          rfl
        _ = List.ofFn (fun i => fy (σ i)) := by
          congr 1
          funext i
          exact congrFun hfp (σ i)
        _ = List.ofFn (fy ∘ σ) := rfl
        _ = z := hσ'.symm
    · intro hq
      have hq' : List.ofFn (fun i => x (p (σ i))) = z := by
        simpa [permList, e, Equiv.mulRight, Equiv.Perm.mul_apply] using hq
      have hl : List.ofFn (fun i => x (p (σ i))) = List.ofFn (fun i => fy (σ i)) := by
        rw [hq', hσ]
      have heqfun : (fun j => x (p j)) ∘ σ = fy ∘ σ := by
        apply ofFn_injective
        simpa [Function.comp_def] using hl
      have hfp : (fun j => x (p j)) = fy := by
        funext j
        have := congrFun heqfun (σ.symm j)
        simpa using this
      simp [permList, hfp, hfy]
  exact Nat.card_congr (e.subtypeEquiv hiff)

private lemma sum_map_sub_one_eq_fin (ks : List ℕ) :
    (ks.map fun (k : ℕ) => (k : ℝ) - 1).sum =
      ∑ i : Fin ks.length, ((ks.get i : ℝ) - 1) := by
  have hmap : ks.map (fun k : ℕ => (k : ℝ) - 1) =
      List.ofFn fun i : Fin ks.length => ((ks.get i : ℝ) - 1) := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [List.getElem_map, List.getElem_ofFn]
  rw [hmap, List.sum_ofFn]

private lemma finset_card_filter_eq_nat_card {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card = Nat.card {x : α // P x} := by
  rw [← Fintype.card_subtype P, ← Nat.card_eq_fintype_card]

private lemma card_perm_arrangedRecords_eq {n : ℕ} (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n)
    {l l' : List (ℕ × ℕ)} (hl : ∀ q ∈ l, q.2 < q.1) (hl' : ∀ q ∈ l', q.2 < q.1)
    (hdeg : l.map Prod.fst = l'.map Prod.fst) :
    Nat.card {p : Equiv.Perm (Fin n) // arrangedRecords x p = l} =
      Nat.card {p : Equiv.Perm (Fin n) // arrangedRecords x p = l'} := by
  classical
  let m : Multiset ℕ := (List.ofFn x : Multiset ℕ)
  have hm : m.sum + 1 = m.card := by
    have hsum : m.sum = ∑ i, x i := by
      dsimp [m]
      exact List.sum_ofFn
    have hcard : m.card = n := by
      dsimp [m]
      simp
    rw [hsum, hcard]
    exact hx
  let L : List (ℕ × ℕ) → Type := fun q =>
    {y : List ℕ // (y : Multiset ℕ) = m ∧ recordRanks 0 y = q}
  let fintypeL (q : List (ℕ × ℕ)) : Fintype (L q) :=
    Fintype.ofSurjective
      (fun p : {p : Equiv.Perm (Fin n) // arrangedRecords x p = q} =>
        (⟨permList x p.1, permList_multiset x p.1, p.2⟩ : L q))
      (by
        intro y
        obtain ⟨p, hp⟩ := exists_permList_eq_of_multiset_eq x y.2.1
        refine ⟨⟨p, ?_⟩, ?_⟩
        · show recordRanks 0 (permList x p) = q
          rw [hp]
          exact y.2.2
        · exact Subtype.ext hp)
  let fintypeLl : Fintype (L l) := fintypeL l
  let fintypeLl' : Fintype (L l') := fintypeL l'
  have hequiv (q : List (ℕ × ℕ)) :
      (Σ y : L q, {p : Equiv.Perm (Fin n) // permList x p = y.1}) ≃
        {p : Equiv.Perm (Fin n) // arrangedRecords x p = q} :=
    Equiv.sigmaSubtypeFiberEquivSubtype (permList x)
      (p := fun p => arrangedRecords x p = q)
      (q := fun y => (y : Multiset ℕ) = m ∧ recordRanks 0 y = q)
      (fun p => ⟨fun hp => ⟨permList_multiset x p, hp⟩, fun hq => hq.2⟩)
  have hcardL : Nat.card (L l) = Nat.card (L l') :=
    card_recordRanks_eq hm hl hl' hdeg
  have hcardLftype : Fintype.card (L l) = Fintype.card (L l') := by
    simpa [Nat.card_eq_fintype_card] using hcardL
  let eL : L l ≃ L l' := Fintype.equivOfCardEq hcardLftype
  calc
    Nat.card {p : Equiv.Perm (Fin n) // arrangedRecords x p = l}
        = Nat.card (Σ y : L l, {p : Equiv.Perm (Fin n) // permList x p = y.1}) :=
            Nat.card_congr (hequiv l).symm
    _ = ∑ y : L l, Nat.card {p : Equiv.Perm (Fin n) // permList x p = y.1} :=
            Nat.card_sigma
    _ = ∑ y : L l', Nat.card {p : Equiv.Perm (Fin n) // permList x p = y.1} :=
            Fintype.sum_equiv eL _ _ (fun y => permFibre_card_eq x y.2.1 (eL y).2.1)
    _ = Nat.card (Σ y : L l', {p : Equiv.Perm (Fin n) // permList x p = y.1}) :=
            Nat.card_sigma.symm
    _ = Nat.card {p : Equiv.Perm (Fin n) // arrangedRecords x p = l'} :=
            Nat.card_congr (hequiv l')

private lemma one_le_of_mem_deg {n : ℕ} {x : Fin n → ℕ} {p : Equiv.Perm (Fin n)} {k : ℕ}
    (hk : k ∈ (arrangedRecords x p).map Prod.fst) : 1 ≤ k := by
  rw [List.mem_map] at hk
  rcases hk with ⟨q, hq, rfl⟩
  have := lt_of_mem_recordRanks hq
  omega

private lemma one_le_of_mem_recordDegrees {n : ℕ} (x : Fin n → ℕ) {ks : List ℕ}
    (h : ks ∈ Finset.univ.image (fun p : Equiv.Perm (Fin n) =>
      (arrangedRecords x p).map Prod.fst)) :
    ∀ k ∈ ks, 1 ≤ k := by
  rcases Finset.mem_image.mp h with ⟨p, -, rfl⟩
  intro k hk
  exact one_le_of_mem_deg hk

private abbrev RankSpace (ks : List ℕ) := (i : Fin ks.length) → Fin (ks.get i)

private def defaultRanks (ks : List ℕ) (hks : ∀ k ∈ ks, 1 ≤ k) : RankSpace ks :=
  fun i => ⟨0, by
    have h := hks (ks.get i) (List.get_mem ks i)
    omega⟩

private def zipRanks (ks : List ℕ) (R : RankSpace ks) : List (ℕ × ℕ) :=
  List.ofFn fun i : Fin ks.length => (ks.get i, (R i : ℕ))

private lemma zipRanks_map_fst (ks : List ℕ) (R : RankSpace ks) :
    (zipRanks ks R).map Prod.fst = ks := by
  rw [zipRanks]
  have hmap : (List.ofFn fun i : Fin ks.length => (ks.get i, (R i : ℕ))).map Prod.fst =
      List.ofFn fun i : Fin ks.length => ks.get i := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, List.ofFn_get]

private lemma zipRanks_map_snd (ks : List ℕ) (R : RankSpace ks) :
    (zipRanks ks R).map Prod.snd = List.ofFn fun i : Fin ks.length => (R i : ℕ) := by
  rw [zipRanks]
  have hmap : (List.ofFn fun i : Fin ks.length => (ks.get i, (R i : ℕ))).map Prod.snd =
      List.ofFn fun i : Fin ks.length => (R i : ℕ) := by
    rw [List.map_ofFn]
    rfl
  exact hmap

private lemma zipRanks_mem_lt (ks : List ℕ) (R : RankSpace ks) {q : ℕ × ℕ}
    (hq : q ∈ zipRanks ks R) : q.2 < q.1 := by
  rw [zipRanks, List.mem_ofFn] at hq
  rcases hq with ⟨i, rfl⟩
  exact (R i).isLt

private lemma zipRanks_injective (ks : List ℕ) : Function.Injective (zipRanks ks) := by
  intro R S h
  have hmap := congrArg (fun l : List (ℕ × ℕ) => l.map Prod.snd) h
  have hof : List.ofFn (fun i : Fin ks.length => (R i : ℕ)) =
      List.ofFn (fun i : Fin ks.length => (S i : ℕ)) := by
    simpa [zipRanks_map_snd] using hmap
  have hfun := ofFn_injective hof
  funext i
  exact Fin.ext (congrFun hfun i)

private lemma ofFn_pair_eq_zip {α β : Type*} {n : ℕ} (f : Fin n → α) (g : Fin n → β) :
    List.ofFn (fun i => (f i, g i)) = List.zip (List.ofFn f) (List.ofFn g) := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp [List.getElem_zip, List.getElem_ofFn]

private lemma zipRanks_eq_zip (ks : List ℕ) (R : RankSpace ks) :
    zipRanks ks R = List.zip ks (List.ofFn fun i : Fin ks.length => (R i : ℕ)) := by
  rw [zipRanks]
  have := ofFn_pair_eq_zip (fun i : Fin ks.length => ks.get i)
    (fun i : Fin ks.length => (R i : ℕ))
  rw [this, List.ofFn_get]

private lemma exists_zipRanks_eq {ks : List ℕ} {l : List (ℕ × ℕ)}
    (hdeg : l.map Prod.fst = ks) (hlt : ∀ q ∈ l, q.2 < q.1) :
    ∃ R : RankSpace ks, zipRanks ks R = l := by
  induction ks generalizing l with
  | nil =>
      have hl : l = [] := by
        cases l with
        | nil => rfl
        | cons q l => simp at hdeg
      subst hl
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      simp [zipRanks]
  | cons k ks ih =>
      cases l with
      | nil => simp at hdeg
      | cons q l =>
          simp only [List.map_cons, List.cons.injEq] at hdeg
          obtain ⟨hq1, hdeg'⟩ := hdeg
          obtain ⟨R', hR'⟩ := ih hdeg' (fun p hp => hlt p (by simp [hp]))
          have hqlt : q.2 < k := by
            have := hlt q (by simp)
            simpa [hq1] using this
          let R : RankSpace (k :: ks) := fun i =>
            Fin.cases
              (motive := fun i => Fin ((k :: ks).get i))
              ⟨q.2, by simpa using hqlt⟩
              (fun j => Fin.cast (by simp) (R' j))
              i
          have hsecond : List.ofFn (fun i : Fin (k :: ks).length => (R i : ℕ)) =
              (q :: l).map Prod.snd := by
            rw [List.ofFn_succ, List.map_cons]
            rw [List.cons.injEq]
            constructor
            · change (R 0).val = q.2
              simp only [R, Fin.cases_zero]
            · have hsucc : (fun i : Fin ks.length => (R i.succ : ℕ)) =
                  fun i : Fin ks.length => (R' i : ℕ) := by
                funext i
                simp only [R, Fin.cases_succ]
                rfl
              rw [hsucc, ← zipRanks_map_snd ks R', hR']
          refine ⟨R, ?_⟩
          have hdeg_orig : (q :: l).map Prod.fst = k :: ks := by
            simp [hq1, hdeg']
          have hzip := List.zip_of_prod
            (l := k :: ks) (l' := List.ofFn fun i : Fin (k :: ks).length => (R i : ℕ))
            hdeg_orig hsecond.symm
          rw [zipRanks_eq_zip]
          exact hzip.symm

private lemma recordExcess_of_map_fst_eq {l : List (ℕ × ℕ)} {ks : List ℕ}
    (h : l.map Prod.fst = ks) :
    recordExcess l = (ks.map fun (k : ℕ) => (k : ℝ) - 1).sum := by
  rw [recordExcess, ← h, List.map_map]
  rfl

private lemma sum_snd_zipRanks (ks : List ℕ) (R : RankSpace ks) :
    ((zipRanks ks R).map fun q => (q.2 : ℝ)).sum =
      ∑ i : Fin ks.length, ((R i : ℕ) : ℝ) := by
  rw [zipRanks]
  have hmap : (List.ofFn (fun i : Fin ks.length => (ks.get i, (R i : ℕ)))).map
      (fun q => (q.2 : ℝ)) =
      List.ofFn (fun i : Fin ks.length => ((R i : ℕ) : ℝ)) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap, List.sum_ofFn]

private lemma recordExcess_zipRanks (ks : List ℕ) (R : RankSpace ks) :
    recordExcess (zipRanks ks R) = (ks.map fun (k : ℕ) => (k : ℝ) - 1).sum :=
  recordExcess_of_map_fst_eq (zipRanks_map_fst ks R)

private lemma uniformOn_univ_eq_nat_card {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] [DecidableEq Ω] (S : Set Ω) :
    uniformOn (univ : Set Ω) S =
      (Nat.card {x : Ω // x ∈ S} : ENNReal) / (Fintype.card Ω : ENNReal) := by
  classical
  have hcard : Nat.card {x : Ω // x ∈ S} =
      (Finset.univ.filter fun x => x ∈ S).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard]
  have hcoe : ((Finset.univ.filter fun x => x ∈ S : Finset Ω) : Set Ω) = S := by
    ext x
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 : uniformOn (univ : Set Ω) S =
      uniformOn (univ : Set Ω) ((Finset.univ.filter fun x => x ∈ S : Finset Ω) : Set Ω) := by
    rw [hcoe]
  rw [h1]
  rw [show (univ : Set Ω) = ((Finset.univ : Finset Ω) : Set Ω) from by simp]
  rw [uniformOn_apply_finset (s := (Finset.univ : Finset Ω))
    (t := Finset.univ.filter fun x => x ∈ S)]
  simp

private lemma uniformOn_eq_sum_deg {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (x : Fin n → ℕ)
    (S : Set (Equiv.Perm (Fin n))) :
    uniformOn (univ : Set (Equiv.Perm (Fin n))) S =
      ∑ ks ∈ Finset.univ.image (fun p : Equiv.Perm (Fin n) =>
          (arrangedRecords x p).map Prod.fst),
        uniformOn (univ : Set (Equiv.Perm (Fin n)))
          {p | p ∈ S ∧ (arrangedRecords x p).map Prod.fst = ks} := by
  classical
  let Ω := Equiv.Perm (Fin n)
  let deg : Ω → List ℕ := fun p => (arrangedRecords x p).map Prod.fst
  let I : Finset (List ℕ) := Finset.univ.image deg
  let s : Finset Ω := Finset.univ.filter fun p : Ω => p ∈ S
  have hScard : Nat.card {p : Ω // p ∈ S} = s.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard : s.card = ∑ ks ∈ I, (s.filter fun p : Ω => deg p = ks).card := by
    have H : (s : Set Ω).MapsTo deg I := by
      intro p _
      exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
    exact Finset.card_eq_sum_card_fiberwise (f := deg) (s := s) (t := I) H
  have hsumcard : Nat.card {p : Ω // p ∈ S} =
      ∑ ks ∈ I, Nat.card {p : Ω // p ∈ S ∧ deg p = ks} := by
    calc
      Nat.card {p : Ω // p ∈ S} = s.card := hScard
      _ = ∑ ks ∈ I, (s.filter fun p : Ω => deg p = ks).card := hcard
      _ = ∑ ks ∈ I, Nat.card {p : Ω // p ∈ S ∧ deg p = ks} := by
            apply Finset.sum_congr rfl
            intro ks _
            have h : (s.filter fun p : Ω => deg p = ks) =
                Finset.univ.filter (fun p : Ω => p ∈ S ∧ deg p = ks) := by
              ext p
              simp [s]
            rw [h, finset_card_filter_eq_nat_card]
  rw [uniformOn_univ_eq_nat_card (S := S)]
  have hterm : ∀ ks ∈ I,
      uniformOn (univ : Set Ω) {p | p ∈ S ∧ deg p = ks} =
        (Nat.card {p : Ω // p ∈ S ∧ deg p = ks} : ENNReal) /
          (Fintype.card Ω : ENNReal) := by
    intro ks _
    exact uniformOn_univ_eq_nat_card (S := {p : Ω | p ∈ S ∧ deg p = ks})
  rw [Finset.sum_congr rfl hterm]
  rw [← ENNReal.sum_div]
  congr 1
  rw [← Nat.cast_sum, hsumcard]

private lemma ennreal_ratio_cancel (A B O Q : ENNReal) (hO0 : O ≠ 0) (hOtop : O ≠ ⊤)
    (hQ0 : Q ≠ 0) (hQtop : Q ≠ ⊤) :
    A * B / O = (Q * B / O) * (A / Q) := by
  calc
    A * B / O = (B * A) / O := by rw [mul_comm A B]
    _ = (Q * (B * A)) / (Q * O) := by
          rw [ENNReal.mul_div_mul_left _ _ hQ0 hQtop]
    _ = ((Q * B) * A) / (O * Q) := by
          rw [mul_assoc, mul_comm O Q]
    _ = (Q * B) / O * (A / Q) := by
          exact ENNReal.mul_div_mul_comm (a := Q * B) (b := A) (c := O) (d := Q)
            (Or.inl hO0) (Or.inl hOtop)

private lemma uniformOn_conditional_records {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n)
    {ks : List ℕ} (hks : ∀ k ∈ ks, 1 ≤ k) (E : Set (List (ℕ × ℕ))) :
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | (arrangedRecords x p).map Prod.fst = ks ∧ arrangedRecords x p ∈ E} =
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | (arrangedRecords x p).map Prod.fst = ks} *
    uniformOn (univ : Set (RankSpace ks))
      {R | zipRanks ks R ∈ E} := by
  classical
  let Ω := Equiv.Perm (Fin n)
  let l0 : List (ℕ × ℕ) := zipRanks ks (defaultRanks ks hks)
  let C : ℕ := Nat.card {p : Ω // arrangedRecords x p = l0}
  let D : Finset Ω := Finset.univ.filter fun p => (arrangedRecords x p).map Prod.fst = ks
  let DE : Finset Ω := Finset.univ.filter fun p =>
    (arrangedRecords x p).map Prod.fst = ks ∧ arrangedRecords x p ∈ E
  let Rset : Finset (RankSpace ks) := Finset.univ.filter fun R => zipRanks ks R ∈ E
  let V : Finset (List (ℕ × ℕ)) :=
    (Finset.univ : Finset (RankSpace ks)).image (zipRanks ks)
  let fibre (l : List (ℕ × ℕ)) : Finset Ω :=
    Finset.univ.filter fun p => arrangedRecords x p = l
  have hD_union : D = V.biUnion fibre := by
    ext p
    simp only [D, V, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, fibre, Finset.mem_image]
    constructor
    · intro hpdeg
      have hlt : ∀ q ∈ arrangedRecords x p, q.2 < q.1 :=
        fun q hq => lt_of_mem_recordRanks hq
      obtain ⟨R, hR⟩ := exists_zipRanks_eq (l := arrangedRecords x p) hpdeg hlt
      exact ⟨zipRanks ks R, ⟨R, rfl⟩, hR.symm⟩
    · rintro ⟨l, ⟨R, hR⟩, hpl⟩
      rw [← hR] at hpl
      rw [hpl]
      exact zipRanks_map_fst ks R
  have hdisj : (V : Set (List (ℕ × ℕ))).PairwiseDisjoint fibre := by
    intro a _ b _ hab
    change Disjoint (fibre a) (fibre b)
    rw [Finset.disjoint_left]
    intro p hpa hpb
    exact hab ((Finset.mem_filter.mp hpa).2.symm.trans (Finset.mem_filter.mp hpb).2)
  have hfibre_card : ∀ l ∈ V, (fibre l).card = C := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨R, -, rfl⟩
    have hdeg : (zipRanks ks R).map Prod.fst = l0.map Prod.fst := by
      rw [zipRanks_map_fst]
      dsimp [l0]
      rw [zipRanks_map_fst]
    have hnat := card_perm_arrangedRecords_eq x hx
      (fun q hq => zipRanks_mem_lt ks R hq)
      (fun q hq => zipRanks_mem_lt ks (defaultRanks ks hks) hq) hdeg
    dsimp [fibre, C]
    rw [finset_card_filter_eq_nat_card]
    exact hnat
  have hDcard : D.card = Fintype.card (RankSpace ks) * C := by
    rw [hD_union, Finset.card_biUnion hdisj]
    have hVcard : V.card = Fintype.card (RankSpace ks) := by
      dsimp [V]
      rw [Finset.card_image_of_injective _ (zipRanks_injective ks)]
      simp
    calc
      ∑ l ∈ V, (fibre l).card = ∑ _l ∈ V, C := Finset.sum_congr rfl hfibre_card
      _ = V.card * C := by simp [Finset.sum_const]
      _ = Fintype.card (RankSpace ks) * C := by rw [hVcard]
  have hDE_union : DE = (V.filter fun l => l ∈ E).biUnion fibre := by
    ext p
    simp only [DE, V, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, fibre, Finset.mem_image]
    constructor
    · rintro ⟨hpdeg, hpE⟩
      have hlt : ∀ q ∈ arrangedRecords x p, q.2 < q.1 :=
        fun q hq => lt_of_mem_recordRanks hq
      obtain ⟨R, hR⟩ := exists_zipRanks_eq (l := arrangedRecords x p) hpdeg hlt
      refine ⟨zipRanks ks R, ⟨⟨R, rfl⟩, ?_⟩, hR.symm⟩
      rwa [hR]
    · rintro ⟨l, ⟨⟨R, hR⟩, hlE⟩, hpl⟩
      rw [← hR] at hpl hlE
      rw [hpl]
      exact ⟨zipRanks_map_fst ks R, hlE⟩
  have hdisjE : ((V.filter fun l => l ∈ E : Finset (List (ℕ × ℕ))) : Set _).PairwiseDisjoint
      fibre := by
    intro a ha b hb hab
    exact hdisj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  have hDEcard : DE.card = Rset.card * C := by
    rw [hDE_union, Finset.card_biUnion hdisjE]
    calc
      ∑ l ∈ V.filter (fun l => l ∈ E), (fibre l).card
          = ∑ _l ∈ V.filter (fun l => l ∈ E), C := by
              apply Finset.sum_congr rfl
              intro l hl
              exact hfibre_card l (Finset.mem_filter.mp hl).1
      _ = (V.filter fun l => l ∈ E).card * C := by
            simp [Finset.sum_const]
      _ = Rset.card * C := by
            congr 1
            dsimp [V, Rset]
            rw [Finset.filter_image]
            exact Finset.card_image_of_injective _ (zipRanks_injective ks)
  have hDEu : uniformOn (univ : Set Ω)
      {p | (arrangedRecords x p).map Prod.fst = ks ∧ arrangedRecords x p ∈ E} =
      (DE.card : ENNReal) / (Fintype.card Ω : ENNReal) := by
    rw [uniformOn_univ_eq_nat_card]
    have hc : Nat.card {p : Ω // p ∈
        {p : Ω | (arrangedRecords x p).map Prod.fst = ks ∧ arrangedRecords x p ∈ E}} =
        DE.card := by
      dsimp [DE]
      exact (finset_card_filter_eq_nat_card _).symm
    rw [hc]
  have hDu : uniformOn (univ : Set Ω)
      {p | (arrangedRecords x p).map Prod.fst = ks} =
      (D.card : ENNReal) / (Fintype.card Ω : ENNReal) := by
    rw [uniformOn_univ_eq_nat_card]
    have hc : Nat.card {p : Ω // p ∈
        {p : Ω | (arrangedRecords x p).map Prod.fst = ks}} = D.card := by
      dsimp [D]
      exact (finset_card_filter_eq_nat_card _).symm
    rw [hc]
  have hRu : uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E} =
      (Rset.card : ENNReal) / (Fintype.card (RankSpace ks) : ENNReal) := by
    rw [uniformOn_univ_eq_nat_card]
    have hc : Nat.card {R : RankSpace ks // R ∈
        {R : RankSpace ks | zipRanks ks R ∈ E}} = Rset.card := by
      dsimp [Rset]
      exact (finset_card_filter_eq_nat_card _).symm
    rw [hc]
  rw [hDEu, hDu, hRu, hDEcard, hDcard]
  simp only [Nat.cast_mul]
  have hOpos : 0 < Fintype.card Ω := Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin n)⟩
  have hQpos : 0 < Fintype.card (RankSpace ks) :=
    Fintype.card_pos_iff.mpr ⟨defaultRanks ks hks⟩
  have hO0 : (Fintype.card Ω : ENNReal) ≠ 0 := by
    exact_mod_cast (ne_of_gt hOpos)
  have hOtop : (Fintype.card Ω : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  have hQ0 : (Fintype.card (RankSpace ks) : ENNReal) ≠ 0 := by
    exact_mod_cast (ne_of_gt hQpos)
  have hQtop : (Fintype.card (RankSpace ks) : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  exact ennreal_ratio_cancel _ _ _ _ hO0 hOtop hQ0 hQtop

private lemma sum_drop_take_filter_map_eq {α : Type*} (l : List α) (a b : ℕ)
    (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    ((((l.take b).drop a).filter p).map f).sum =
      ∑ i : Fin l.length,
        if a ≤ (i : ℕ) ∧ (i : ℕ) < b ∧ p (l.get i) then f (l.get i) else 0 := by
  induction b generalizing l a with
  | zero => simp
  | succ b ih =>
      cases l with
      | nil => simp
      | cons x xs =>
          cases a with
          | zero =>
              simp only [List.take_succ_cons, List.drop_zero]
              by_cases hp : p x
              · have hdec : decide (p x) = true := by simp [hp]
                rw [List.filter_cons (p := fun b => decide (p b)), ite_eq_left hdec,
                  List.map_cons, List.sum_cons]
                change f x + (List.map f (List.filter (fun b => decide (p b))
                    (List.drop 0 (List.take b xs)))).sum = _
                rw [ih xs 0]
                simp only [List.length_cons]
                rw [Fin.sum_univ_succ]
                simp [hp]
              · have hdec : decide (p x) = false := by simp [hp]
                rw [List.filter_cons (p := fun b => decide (p b)),
                  ite_eq_right (by simp [hdec])]
                change (List.map f (List.filter (fun b => decide (p b))
                    (List.drop 0 (List.take b xs)))).sum = _
                rw [ih xs 0]
                simp only [List.length_cons]
                rw [Fin.sum_univ_succ]
                simp [hp]
          | succ a =>
              simp only [List.take_succ_cons, List.drop_succ_cons]
              rw [ih xs a]
              simp only [List.length_cons]
              rw [Fin.sum_univ_succ]
              simp

private lemma windowSum_zipRanks (B : ℕ) (c : ℕ × ℕ → ℝ) (ks : List ℕ) (R : RankSpace ks)
    (a b : ℕ) :
    windowSum B c (zipRanks ks R) a b =
      ∑ i : Fin ks.length,
        if a ≤ (i : ℕ) ∧ (i : ℕ) < b ∧ ks.get i ≤ B then c (ks.get i, (R i : ℕ)) else 0 := by
  classical
  rw [windowSum]
  have h := sum_drop_take_filter_map_eq (l := zipRanks ks R) (a := a) (b := b)
    (p := fun q : ℕ × ℕ => q.1 ≤ B) (f := c)
  rw [h]
  have hlen : (zipRanks ks R).length = ks.length := by simp [zipRanks]
  let e : Fin (zipRanks ks R).length ≃ Fin ks.length := finCongr hlen
  have hget : ∀ i : Fin (zipRanks ks R).length,
      (zipRanks ks R).get i =
        (ks.get (finCongr hlen i), (R (finCongr hlen i) : ℕ)) := by
    intro i
    rw [List.get_eq_getElem]
    simp only [zipRanks, List.getElem_ofFn]
    apply Prod.ext <;> congr 1
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  rw [hget i]
  simp [e]

private def collapsedDegree (B k : ℕ) : ℕ := if k ≤ B then k else 1

private def freeDegree (B k : ℕ) : ℕ := if k ≤ B then 1 else k

private def collapseCoord (B k : ℕ) (r : Fin k) : Fin (collapsedDegree B k) :=
  if h : k ≤ B then ⟨r.val, by simp [collapsedDegree, h, r.isLt]⟩
  else ⟨0, by simp [collapsedDegree, h]⟩

private def collapseFun {N : ℕ} (k : Fin N → ℕ) (B : ℕ)
    (R : (i : Fin N) → Fin (k i)) : (i : Fin N) → Fin (collapsedDegree B (k i)) :=
  fun i => collapseCoord B (k i) (R i)

private def collapseInv {N : ℕ} (k : Fin N → ℕ) (B : ℕ)
    (s : (i : Fin N) → Fin (collapsedDegree B (k i)))
    (q : (i : Fin N) → Fin (freeDegree B (k i))) : (i : Fin N) → Fin (k i) :=
  fun i =>
    if h : k i ≤ B then
      ⟨(s i).val, by simpa [collapsedDegree, h] using (s i).isLt⟩
    else
      ⟨(q i).val, by
        have hq : (q i).val < freeDegree B (k i) := (q i).isLt
        simpa [freeDegree, h] using hq⟩

private def collapseFree {N : ℕ} (k : Fin N → ℕ) (B : ℕ)
    (R : (i : Fin N) → Fin (k i)) : (i : Fin N) → Fin (freeDegree B (k i)) :=
  fun i =>
    if h : k i ≤ B then ⟨0, by simp [freeDegree, h]⟩
    else ⟨(R i).val, by
      have hr : (R i).val < k i := (R i).isLt
      simp [freeDegree, h]⟩

private lemma collapseFun_collapseInv {N : ℕ} (k : Fin N → ℕ) (B : ℕ)
    (s : (i : Fin N) → Fin (collapsedDegree B (k i)))
    (q : (i : Fin N) → Fin (freeDegree B (k i))) :
    collapseFun k B (collapseInv k B s q) = s := by
  funext i
  by_cases h : k i ≤ B
  · apply Fin.ext
    simp [collapseFun, collapseCoord, collapseInv, h]
  · apply Fin.ext
    have hs0 : (s i).val = 0 := by
      have := (s i).isLt
      simpa [collapsedDegree, h] using this
    simp [collapseFun, collapseCoord, h, hs0]

private lemma collapseInv_collapseFun {N : ℕ} (k : Fin N → ℕ) (B : ℕ)
    (s : (i : Fin N) → Fin (collapsedDegree B (k i)))
    (R : {R : (i : Fin N) → Fin (k i) // collapseFun k B R = s}) :
    collapseInv k B s (collapseFree k B R.1) = R.1 := by
  funext i
  by_cases h : k i ≤ B
  · apply Fin.ext
    have hRi := congrArg Fin.val (congrFun R.2 i)
    have hv : (R.1 i).val = (s i).val := by
      simpa [collapseFun, collapseCoord, h] using hRi
    simp [collapseInv, h, hv]
  · apply Fin.ext
    simp [collapseInv, collapseFree, h]

private lemma collapseFree_collapseInv {N : ℕ} (k : Fin N → ℕ) (B : ℕ)
    (s : (i : Fin N) → Fin (collapsedDegree B (k i)))
    (q : (i : Fin N) → Fin (freeDegree B (k i))) :
    collapseFree k B (collapseInv k B s q) = q := by
  funext i
  by_cases h : k i ≤ B
  · apply Fin.ext
    have hq0 : (q i).val = 0 := by
      have := (q i).isLt
      simpa [freeDegree, h] using this
    simp [collapseFree, h, hq0]
  · apply Fin.ext
    simp [collapseFree, collapseInv, h]

private def collapseFibreEquiv {N : ℕ} (k : Fin N → ℕ) (B : ℕ)
    (s : (i : Fin N) → Fin (collapsedDegree B (k i))) :
    {R : (i : Fin N) → Fin (k i) // collapseFun k B R = s} ≃
      ((i : Fin N) → Fin (freeDegree B (k i))) where
  toFun R := collapseFree k B R.1
  invFun q := ⟨collapseInv k B s q, collapseFun_collapseInv k B s q⟩
  left_inv R := by
    apply Subtype.ext
    exact collapseInv_collapseFun k B s R
  right_inv q := collapseFree_collapseInv k B s q

private lemma card_collapse_fibre {N : ℕ} (k : Fin N → ℕ) (B : ℕ)
    (s : (i : Fin N) → Fin (collapsedDegree B (k i))) :
    Fintype.card {R : (i : Fin N) → Fin (k i) // collapseFun k B R = s} =
      ∏ i : Fin N, freeDegree B (k i) := by
  rw [Fintype.card_congr (collapseFibreEquiv k B s)]
  rw [Fintype.card_pi]
  simp

private lemma uniformOn_collapse_eq {N : ℕ} (k : Fin N → ℕ) (hk : ∀ i, 1 ≤ k i) (B : ℕ)
    (S : Set ((i : Fin N) → Fin (collapsedDegree B (k i)))) :
    uniformOn (univ : Set ((i : Fin N) → Fin (k i)))
        (collapseFun k B ⁻¹' S) =
      uniformOn (univ : Set ((i : Fin N) → Fin (collapsedDegree B (k i)))) S := by
  classical
  let Ω := (i : Fin N) → Fin (k i)
  let Ω' := (i : Fin N) → Fin (collapsedDegree B (k i))
  let Φ : Ω → Ω' := collapseFun k B
  let D : ℕ := ∏ i : Fin N, freeDegree B (k i)
  have hfib : ∀ s : Ω', (Finset.univ.filter fun R : Ω => Φ R = s).card = D := by
    intro s
    rw [finset_card_filter_eq_nat_card]
    rw [Nat.card_eq_fintype_card]
    dsimp [Φ, D]
    exact card_collapse_fibre k B s
  have hcardΩ : Fintype.card Ω = Fintype.card Ω' * D := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Φ) (s := (Finset.univ : Finset Ω))
      (t := (Finset.univ : Finset Ω')) (by intro a _; simp)
    rw [Finset.card_univ] at h
    simpa [hfib, Finset.sum_const] using h
  let A : Finset Ω := Finset.univ.filter fun R => Φ R ∈ S
  let T : Finset Ω' := Finset.univ.filter fun s => s ∈ S
  have hA : A.card = T.card * D := by
    have h := Finset.card_eq_sum_card_fiberwise (f := Φ) (s := A) (t := T) (by
      intro R hR
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hR).2⟩)
    have hinner : ∀ s ∈ T, (A.filter fun R : Ω => Φ R = s).card = D := by
      intro s hs
      have hset : (A.filter fun R : Ω => Φ R = s) =
          Finset.univ.filter fun R : Ω => Φ R = s := by
        ext R
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro h
          exact h.2
        · intro h
          exact ⟨by rw [h]; exact (Finset.mem_filter.mp hs).2, h⟩
      rw [hset]
      exact hfib s
    calc
      A.card = ∑ s ∈ T, (A.filter fun R : Ω => Φ R = s).card := h
      _ = ∑ _s ∈ T, D := Finset.sum_congr rfl hinner
      _ = T.card * D := by simp [Finset.sum_const]
  have hDpos : 0 < D := by
    apply Finset.prod_pos
    intro i _
    by_cases h : k i ≤ B
    · simp [freeDegree, h]
    · have hki := hk i
      simp [freeDegree, h]
      omega
  have hD0 : (D : ENNReal) ≠ 0 := by exact_mod_cast (ne_of_gt hDpos)
  have hDtop : (D : ENNReal) ≠ ⊤ := ENNReal.coe_ne_top
  have hAu : uniformOn (univ : Set Ω) (Φ ⁻¹' S) =
      (A.card : ENNReal) / (Fintype.card Ω : ENNReal) := by
    rw [uniformOn_univ_eq_nat_card]
    have hc : Nat.card {R : Ω // R ∈ Φ ⁻¹' S} = A.card := by
      dsimp [A]
      exact (finset_card_filter_eq_nat_card _).symm
    rw [hc]
  have hTu : uniformOn (univ : Set Ω') S =
      (T.card : ENNReal) / (Fintype.card Ω' : ENNReal) := by
    rw [uniformOn_univ_eq_nat_card]
    have hc : Nat.card {s : Ω' // s ∈ S} = T.card := by
      dsimp [T]
      exact (finset_card_filter_eq_nat_card _).symm
    rw [hc]
  rw [hAu, hTu, hA, hcardΩ]
  simp only [Nat.cast_mul]
  exact ENNReal.mul_div_mul_right _ _ hD0 hDtop

private lemma measure_windowError_le {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n)
    (B : ℕ) (K : ℝ) {l : ℝ} (hl : 0 < l)
    (c : ℕ × ℕ → ℝ) (hc0 : c (1, 0) = 0)
    (hc_bound : ∀ (N : ℕ) (k : Fin N → ℕ), (∀ i, 1 ≤ k i) → (∀ i, k i ≤ B) →
      uniformOn (univ : Set ((i : Fin N) → Fin (k i)))
        {R | ∃ a b : ℕ, l ≤ |∑ i ∈ Finset.univ.filter
          (fun i : Fin N => a ≤ (i : ℕ) ∧ (i : ℕ) < b), c (k i, (R i : ℕ))|}
        ≤ ENNReal.ofReal (8 * B * (∑ i, ((k i : ℝ) - 1)) / l ^ 2)) :
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | recordExcess (arrangedRecords x p) ≤ K ∧
        ∃ a b, l ≤ |windowSum B c (arrangedRecords x p) a b|} ≤
      ENNReal.ofReal (8 * B * K / l ^ 2) := by
  classical
  let Ω := Equiv.Perm (Fin n)
  let deg : Ω → List ℕ := fun p => (arrangedRecords x p).map Prod.fst
  let I : Finset (List ℕ) := Finset.univ.image deg
  let Ewin : Set (List (ℕ × ℕ)) := {L | ∃ a b, l ≤ |windowSum B c L a b|}
  let target : Set Ω := {p | recordExcess (arrangedRecords x p) ≤ K ∧
    ∃ a b, l ≤ |windowSum B c (arrangedRecords x p) a b|}
  let Cbound : ENNReal := ENNReal.ofReal (8 * B * K / l ^ 2)
  change uniformOn (univ : Set Ω) target ≤ Cbound
  have hI : ∀ ks ∈ I, ∀ k ∈ ks, 1 ≤ k := fun ks hks =>
    one_le_of_mem_recordDegrees x hks
  have hper : ∀ ks ∈ I,
      uniformOn (univ : Set Ω) {p | p ∈ target ∧ deg p = ks} ≤
        uniformOn (univ : Set Ω) {p | deg p = ks} * Cbound := by
    intro ks hksmem
    have hks := hI ks hksmem
    let A : ℝ := (ks.map fun (k : ℕ) => (k : ℝ) - 1).sum
    have hAeq : ∀ p : Ω, deg p = ks → recordExcess (arrangedRecords x p) = A := by
      intro p hp
      exact recordExcess_of_map_fst_eq hp
    have hA0 : 0 ≤ A := by
      rw [show A = ∑ i : Fin ks.length, ((ks.get i : ℝ) - 1) from sum_map_sub_one_eq_fin ks]
      apply Finset.sum_nonneg
      intro i _
      have h1 : (1 : ℝ) ≤ (ks.get i : ℝ) := by
        exact_mod_cast hks (ks.get i) (List.get_mem ks i)
      linarith
    by_cases hAK : A ≤ K
    · have hK0 : 0 ≤ K := le_trans hA0 hAK
      have hset : {p : Ω | p ∈ target ∧ deg p = ks} =
          {p | deg p = ks ∧ arrangedRecords x p ∈ Ewin} := by
        ext p
        constructor
        · intro hp
          dsimp [target] at hp
          exact ⟨hp.2, hp.1.2⟩
        · rintro ⟨hpdeg, hpwin⟩
          refine ⟨?_, hpdeg⟩
          dsimp [target]
          exact ⟨by rw [hAeq p hpdeg]; exact hAK, hpwin⟩
      rw [hset, uniformOn_conditional_records x hx hks Ewin]
      apply mul_le_mul_right
      let k : Fin ks.length → ℕ := fun i => ks.get i
      have hk : ∀ i, 1 ≤ k i := fun i => hks (ks.get i) (List.get_mem ks i)
      have hq_le : uniformOn (univ : Set (RankSpace ks))
          {R | zipRanks ks R ∈ Ewin} ≤ Cbound := by
        by_cases hB : B = 0
        · subst B
          have hempty : {R : RankSpace ks | zipRanks ks R ∈ Ewin} = ∅ := by
            ext R
            simp only [Set.mem_ofPred_eq, Ewin, Set.mem_empty_iff_false, iff_false]
            rintro ⟨a, b, hle⟩
            have hzero : windowSum 0 c (zipRanks ks R) a b = 0 := by
              rw [windowSum_zipRanks]
              apply Finset.sum_eq_zero
              intro i _
              have h1 := hk i
              dsimp [k] at h1
              have hnot : ¬ (a ≤ (i : ℕ) ∧ (i : ℕ) < b ∧ ks.get i ≤ 0) := by
                rintro ⟨_, _, hle⟩
                exact (not_le_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one h1)) hle
              rw [ite_eq_right hnot]
            rw [hzero, abs_zero] at hle
            linarith
          rw [hempty, uniformOn_empty]
          simp [Cbound]
        · have hBpos : 0 < B := Nat.pos_of_ne_zero hB
          let k' : Fin ks.length → ℕ := fun i => collapsedDegree B (k i)
          have hk' : ∀ i, 1 ≤ k' i := by
            intro i
            by_cases h : k i ≤ B
            · have h1 := hk i
              simp [k', collapsedDegree, h]
              omega
            · simp [k', collapsedDegree, h]
          have hk'B : ∀ i, k' i ≤ B := by
            intro i
            by_cases h : k i ≤ B
            · simp [k', collapsedDegree, h]
            · have := hBpos
              simp [k', collapsedDegree, h]
              omega
          let E' : Set ((i : Fin ks.length) → Fin (k' i)) :=
            {R' | ∃ a b : ℕ, l ≤ |∑ i ∈ Finset.univ.filter
              (fun i : Fin ks.length => a ≤ (i : ℕ) ∧ (i : ℕ) < b),
                c (k' i, (R' i : ℕ))|}
          have hsum_eq : ∀ (R : (i : Fin ks.length) → Fin (k i)) (a b : ℕ),
              windowSum B c (zipRanks ks R) a b =
                ∑ i ∈ Finset.univ.filter
                  (fun i : Fin ks.length => a ≤ (i : ℕ) ∧ (i : ℕ) < b),
                  c (k' i, ((collapseFun k B R i : Fin (k' i)) : ℕ)) := by
            intro R a b
            rw [windowSum_zipRanks]
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl
            intro i _
            by_cases hP : a ≤ (i : ℕ) ∧ (i : ℕ) < b
            · by_cases h : k i ≤ B
              · have h' : ks.get i ≤ B := h
                have hP' : a ≤ (i : ℕ) ∧ (i : ℕ) < b ∧ ks.get i ≤ B :=
                  ⟨hP.1, hP.2, h'⟩
                have hk'eq : k' i = ks.get i := by
                  dsimp [k', collapsedDegree, k]
                  exact ite_eq_left h'
                have hcol : ((collapseFun k B R i : Fin (k' i)) : ℕ) = (R i : ℕ) := by
                  dsimp [collapseFun, collapseCoord, k, k']
                  split_ifs with hh
                  · rfl
                  · exact absurd h' hh
                rw [ite_eq_left hP', ite_eq_left hP]
                simp [hk'eq, hcol]
              · have h' : ¬ ks.get i ≤ B := h
                have hneg : ¬ (a ≤ (i : ℕ) ∧ (i : ℕ) < b ∧ ks.get i ≤ B) :=
                  fun hc => h' hc.2.2
                have hk'eq : k' i = 1 := by
                  dsimp [k', collapsedDegree, k]
                  exact ite_eq_right h'
                have hcol : ((collapseFun k B R i : Fin (k' i)) : ℕ) = 0 := by
                  dsimp [collapseFun, collapseCoord, k, k']
                  split_ifs with hh
                  · exact absurd hh h'
                  · rfl
                rw [ite_eq_right hneg, ite_eq_left hP]
                simp [hk'eq, hcol, hc0]
            · have hneg : ¬ (a ≤ (i : ℕ) ∧ (i : ℕ) < b ∧ ks.get i ≤ B) :=
                fun hc => hP ⟨hc.1, hc.2.1⟩
              rw [ite_eq_right hneg, ite_eq_right hP]
          have hpre : {R : RankSpace ks | zipRanks ks R ∈ Ewin} =
              collapseFun k B ⁻¹' E' := by
            ext R
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Ewin, E']
            constructor
            · rintro ⟨a, b, hle⟩
              refine ⟨a, b, ?_⟩
              rwa [← hsum_eq R a b]
            · rintro ⟨a, b, hle⟩
              refine ⟨a, b, ?_⟩
              rwa [hsum_eq R a b]
          have hEqMeasure : uniformOn (univ : Set (RankSpace ks))
              {R | zipRanks ks R ∈ Ewin} =
              uniformOn (univ : Set ((i : Fin ks.length) → Fin (k' i))) E' := by
            rw [hpre]
            exact uniformOn_collapse_eq k hk B E'
          have hbound := hc_bound ks.length k' hk' hk'B
          calc
            uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ Ewin}
                = uniformOn (univ : Set ((i : Fin ks.length) → Fin (k' i))) E' :=
                    hEqMeasure
            _ ≤ ENNReal.ofReal (8 * B * (∑ i, ((k' i : ℝ) - 1)) / l ^ 2) := hbound
            _ ≤ Cbound := by
                  apply ENNReal.ofReal_le_ofReal
                  have hsumle : ∑ i : Fin ks.length, ((k' i : ℝ) - 1) ≤ A := by
                    rw [show A = ∑ i : Fin ks.length, ((ks.get i : ℝ) - 1) from
                      sum_map_sub_one_eq_fin ks]
                    apply Finset.sum_le_sum
                    intro i _
                    have hle_nat : collapsedDegree B (k i) ≤ k i := by
                      by_cases h : k i ≤ B
                      · simp [collapsedDegree, h]
                      · have hki := hk i
                        simp [collapsedDegree, h]
                        omega
                    have hcast : (collapsedDegree B (k i) : ℝ) ≤ (k i : ℝ) := by
                      exact_mod_cast hle_nat
                    simp only [k']
                    linarith
                  have hBreal : (0 : ℝ) ≤ 8 * (B : ℝ) := by positivity
                  have hnum : 8 * (B : ℝ) * (∑ i, ((k' i : ℝ) - 1)) ≤ 8 * (B : ℝ) * K :=
                    mul_le_mul_of_nonneg_left (le_trans hsumle hAK) hBreal
                  exact div_le_div_of_nonneg_right hnum (sq_nonneg l)
      exact hq_le
    · have hset_empty : {p : Ω | p ∈ target ∧ deg p = ks} = ∅ := by
        ext p
        constructor
        · rintro ⟨hp, hpdeg⟩
          dsimp [target] at hp
          have hEx := hp.1
          have heq := hAeq p hpdeg
          have hKA : K < A := lt_of_not_ge hAK
          linarith
        · intro hp
          exact hp.elim
      rw [hset_empty, uniformOn_empty]
      exact zero_le
  have hsum1 : uniformOn (univ : Set Ω) target =
      ∑ ks ∈ I, uniformOn (univ : Set Ω) {p | p ∈ target ∧ deg p = ks} := by
    simpa [Ω, deg, I] using uniformOn_eq_sum_deg x target
  calc
    uniformOn (univ : Set Ω) target
        = ∑ ks ∈ I, uniformOn (univ : Set Ω) {p | p ∈ target ∧ deg p = ks} := hsum1
    _ ≤ ∑ ks ∈ I, uniformOn (univ : Set Ω) {p | deg p = ks} * Cbound :=
          Finset.sum_le_sum hper
    _ = (∑ ks ∈ I, uniformOn (univ : Set Ω) {p | deg p = ks}) * Cbound := by
          rw [Finset.sum_mul]
    _ = uniformOn (univ : Set Ω) (univ : Set Ω) * Cbound := by
          have hpart := uniformOn_eq_sum_deg x (univ : Set Ω)
          have hsum : (∑ ks ∈ I, uniformOn (univ : Set Ω) {p | deg p = ks}) =
              uniformOn (univ : Set Ω) (univ : Set Ω) := by
            have hpart' : uniformOn (univ : Set Ω) (univ : Set Ω) =
                ∑ ks ∈ I, uniformOn (univ : Set Ω) {p | deg p = ks} := by
              simpa [I, deg, Ω, Set.mem_ofPred_eq] using hpart
            exact hpart'.symm
          rw [hsum]
    _ = Cbound := by
          have hu : uniformOn (univ : Set Ω) (univ : Set Ω) = 1 :=
            uniformOn_self Set.finite_univ Set.univ_nonempty
          rw [hu, one_mul]


/-- The total excess at the records exceeds `K` with probability at most twice that of the sum of the
overshoots exceeding `K / 2`. -/
theorem measure_lt_recordExcess_le {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n) (K : ℝ) :
    uniformOn (univ : Set (Equiv.Perm (Fin n))) {p | K < recordExcess (arrangedRecords x p)} ≤
      2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
        {p | K < 2 * ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum} := by
  classical
  let Ω := Equiv.Perm (Fin n)
  let deg : Ω → List ℕ := fun p => (arrangedRecords x p).map Prod.fst
  let I : Finset (List ℕ) := Finset.univ.image deg
  let target1 : Set Ω := {p | K < recordExcess (arrangedRecords x p)}
  let target2 : Set Ω := {p | K < 2 * ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum}
  change uniformOn (univ : Set Ω) target1 ≤ 2 * uniformOn (univ : Set Ω) target2
  have hI : ∀ ks ∈ I, ∀ k ∈ ks, 1 ≤ k := fun ks hks =>
    one_le_of_mem_recordDegrees x hks
  have hper : ∀ ks ∈ I,
      uniformOn (univ : Set Ω) {p | p ∈ target1 ∧ deg p = ks} ≤
        2 * uniformOn (univ : Set Ω) {p | p ∈ target2 ∧ deg p = ks} := by
    intro ks hksmem
    have hks := hI ks hksmem
    let A : ℝ := (ks.map fun (k : ℕ) => (k : ℝ) - 1).sum
    have hAeq : ∀ p : Ω, deg p = ks → recordExcess (arrangedRecords x p) = A := by
      intro p hp
      exact recordExcess_of_map_fst_eq hp
    by_cases hAK : K < A
    · let Dks : Set Ω := {p | deg p = ks}
      let E1 : Set (List (ℕ × ℕ)) :=
        {L | K < 2 * ((L.map fun q => (q.2 : ℝ)).sum)}
      have hset1 : {p : Ω | p ∈ target1 ∧ deg p = ks} = Dks := by
        ext p
        constructor
        · intro hp
          exact hp.2
        · intro hpdeg
          refine ⟨?_, hpdeg⟩
          show K < recordExcess (arrangedRecords x p)
          rw [hAeq p hpdeg]
          exact hAK
      have hset2 : {p : Ω | p ∈ target2 ∧ deg p = ks} =
          {p | deg p = ks ∧ arrangedRecords x p ∈ E1} := by
        ext p
        constructor
        · rintro ⟨hp, hpdeg⟩
          dsimp [target2] at hp
          refine ⟨hpdeg, ?_⟩
          simpa [E1, Set.mem_ofPred_eq] using hp
        · rintro ⟨hpdeg, hpE⟩
          have hp' : K < 2 * ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum := by
            simpa [E1, Set.mem_ofPred_eq] using hpE
          refine ⟨?_, hpdeg⟩
          dsimp [target2]
          exact hp' 
      rw [hset1, hset2, uniformOn_conditional_records x hx hks E1]
      change uniformOn (univ : Set Ω) Dks ≤
        2 * (uniformOn (univ : Set Ω) Dks *
          uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1})
      have hhalf := half_le_measure_sum_uniformRanks (n := ks.length)
        (k := fun i => ks.get i) (fun i => hks (ks.get i) (List.get_mem ks i))
      have hAfin : A = ∑ i : Fin ks.length, ((ks.get i : ℝ) - 1) :=
        sum_map_sub_one_eq_fin ks
      have hsubset : {R : RankSpace ks | ∑ i, ((ks.get i : ℝ) - 1) ≤
          2 * ∑ i, ((R i : ℕ) : ℝ)} ⊆
          {R : RankSpace ks | zipRanks ks R ∈ E1} := by
        intro R hR
        change ∑ i, ((ks.get i : ℝ) - 1) ≤ 2 * ∑ i, ((R i : ℕ) : ℝ) at hR
        show K < 2 * ((zipRanks ks R).map fun q => (q.2 : ℝ)).sum
        rw [sum_snd_zipRanks]
        linarith
      have hqhalf : ENNReal.ofReal (1 / 2) ≤
          uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1} :=
        le_trans hhalf (measure_mono hsubset)
      have hof : ENNReal.ofReal (1 / 2) = (2 : ENNReal)⁻¹ := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
          ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
        norm_num
      have hqinv : (2 : ENNReal)⁻¹ ≤
          uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1} := by
        simpa [hof] using hqhalf
      have htwo : (1 : ENNReal) ≤ 2 *
          uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1} := by
        have h1 : (2 : ENNReal)⁻¹ * 1 ≤
            uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1} := by
          simpa using hqinv
        have := (ENNReal.inv_mul_le_iff (x := 2) (y := 1)
          (z := uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1})
          (by simp) (by simp)).1 h1
        simpa using this
      calc
        uniformOn (univ : Set Ω) Dks
            = uniformOn (univ : Set Ω) Dks * 1 := (mul_one _).symm
        _ ≤ uniformOn (univ : Set Ω) Dks * (2 *
              uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1}) :=
              mul_le_mul_right htwo _
        _ = 2 * (uniformOn (univ : Set Ω) Dks *
              uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1}) := by
              calc
                uniformOn (univ : Set Ω) Dks * (2 *
                    uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1})
                    = (uniformOn (univ : Set Ω) Dks * 2) *
                        uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1} :=
                        (mul_assoc _ _ _).symm
                _ = (2 * uniformOn (univ : Set Ω) Dks) *
                        uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1} := by
                        rw [mul_comm (uniformOn (univ : Set Ω) Dks) 2]
                _ = 2 * (uniformOn (univ : Set Ω) Dks *
                        uniformOn (univ : Set (RankSpace ks)) {R | zipRanks ks R ∈ E1}) :=
                        mul_assoc _ _ _
    · have hset_empty : {p : Ω | p ∈ target1 ∧ deg p = ks} = ∅ := by
        ext p
        constructor
        · rintro ⟨hgt, hpdeg⟩
          dsimp [target1] at hgt
          have heq := hAeq p hpdeg
          have hAle : A ≤ K := le_of_not_gt hAK
          linarith
        · intro hp
          exact hp.elim
      rw [hset_empty, uniformOn_empty]
      exact zero_le
  have hsum1 : uniformOn (univ : Set Ω) target1 =
      ∑ ks ∈ I, uniformOn (univ : Set Ω) {p | p ∈ target1 ∧ deg p = ks} := by
    simpa [Ω, deg, I] using uniformOn_eq_sum_deg x target1
  have hsum2 : uniformOn (univ : Set Ω) target2 =
      ∑ ks ∈ I, uniformOn (univ : Set Ω) {p | p ∈ target2 ∧ deg p = ks} := by
    simpa [Ω, deg, I] using uniformOn_eq_sum_deg x target2
  calc
    uniformOn (univ : Set Ω) target1
        = ∑ ks ∈ I, uniformOn (univ : Set Ω) {p | p ∈ target1 ∧ deg p = ks} := hsum1
    _ ≤ ∑ ks ∈ I, 2 * uniformOn (univ : Set Ω) {p | p ∈ target2 ∧ deg p = ks} :=
          Finset.sum_le_sum hper
    _ = 2 * ∑ ks ∈ I, uniformOn (univ : Set Ω) {p | p ∈ target2 ∧ deg p = ks} := by
          rw [Finset.mul_sum]
    _ = 2 * uniformOn (univ : Set Ω) target2 := by rw [← hsum2]

/-- The variance costs at the records of small degree are close to one third of the overshoots. -/
theorem measure_varianceError_le {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n) (B : ℕ) (K : ℝ)
    {l : ℝ} (hl : 0 < l) :
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | recordExcess (arrangedRecords x p) ≤ K ∧
        ∃ a b, l ≤ |windowSum B varianceError (arrangedRecords x p) a b|} ≤
      ENNReal.ofReal (8 * B * K / l ^ 2) := by
  refine measure_windowError_le x hx B K hl varianceError ?_ ?_
  · simp [varianceError]
  · intro N k hk hkB
    simpa [varianceError] using
      (measure_varianceCost_uniformRanks_le (n := N) (B := B) (l := l) k hk hkB hl)

/-- The distance costs at the records of small degree are close to one half of the overshoots, up to the
bias of the degrees. -/
theorem measure_distanceError_le {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))] (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n) (B : ℕ) (K : ℝ)
    {l : ℝ} (hl : 0 < l) :
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | recordExcess (arrangedRecords x p) ≤ K ∧
        ∃ a b, l ≤ |windowSum B distanceError (arrangedRecords x p) a b|} ≤
      ENNReal.ofReal (8 * B * K / l ^ 2) := by
  refine measure_windowError_le x hx B K hl distanceError ?_ ?_
  · simp [distanceError, distanceBias_one]
  · intro N k hk hkB
    simpa [distanceError] using
      (measure_distanceCost_uniformRanks_le (n := N) (B := B) (l := l) k hk hkB hl)

end LevyMaps
