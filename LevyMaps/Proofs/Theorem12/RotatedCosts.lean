module

public import LevyMaps.Proofs.Theorem12.TwoPointCosts

/-!
# Costs of the small degrees in a rotated uniform arrangement

The estimates of `TwoPointCosts` hold for a uniform arrangement rotated at an index that depends on it,
such as the excursion associated with a bridge, if the two positions are uniform and independent.
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory

/-- The arrangement `p` read from the index `m`, cyclically. -/
def rotatePerm {n : ℕ} (p : Equiv.Perm (Fin n)) (m : ℕ) : Equiv.Perm (Fin n) :=
  p * finRotate n ^ m

variable {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]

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

private def badSet {n : ℕ} (x : Fin n → ℕ) (B : ℕ) (K l : ℝ) (c : ℕ × ℕ → ℝ) :
    Set (Equiv.Perm (Fin n)) :=
  {σ | K < recordExcess (arrangedRecords x σ)} ∪
    {σ | recordExcess (arrangedRecords x σ) ≤ K ∧
      ∃ b : ℕ, l / 3 ≤ |windowSum B c (arrangedRecords x σ) 0 b|}

private lemma measure_badSet_le {n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (x : Fin n → ℕ) (_hx : ∑ i, x i + 1 = n) (B : ℕ) (K : ℝ) {l : ℝ} (hl : 0 < l)
    (c : ℕ × ℕ → ℝ)
    (hc : uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | recordExcess (arrangedRecords x p) ≤ K ∧
        ∃ a b : ℕ, l / 3 ≤ |windowSum B c (arrangedRecords x p) a b|} ≤
      ENNReal.ofReal (8 * (B : ℝ) * K / (l / 3) ^ 2)) :
    uniformOn (univ : Set (Equiv.Perm (Fin n))) (badSet x B K l c) ≤
      ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) +
      uniformOn (univ : Set (Equiv.Perm (Fin n))) {p | K < recordExcess (arrangedRecords x p)} := by
  classical
  let Ω := Equiv.Perm (Fin n)
  let E : Set Ω := {p | K < recordExcess (arrangedRecords x p)}
  let T : Set Ω := {p | recordExcess (arrangedRecords x p) ≤ K ∧
    ∃ a b : ℕ, l / 3 ≤ |windowSum B c (arrangedRecords x p) a b|}
  by_cases hKneg : K < 0
  · have hEuniv : E = Set.univ := by
      ext p
      simp only [E, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hnonneg : 0 ≤ recordExcess (arrangedRecords x p) :=
        recordExcess_nonneg _ (fun q hq => lt_of_mem_recordRanks hq)
      linarith
    have hSle : uniformOn (univ : Set Ω) (badSet x B K l c) ≤ 1 := by
      calc
        _ ≤ uniformOn (univ : Set Ω) (Set.univ : Set Ω) := measure_mono (subset_univ _)
        _ = 1 := uniformOn_self Set.finite_univ Set.univ_nonempty
    have hrhs : (1 : ENNReal) ≤ ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) +
        uniformOn (univ : Set Ω) E := by
      rw [hEuniv, uniformOn_self Set.finite_univ Set.univ_nonempty]
      have hzero : 0 ≤ ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) := zero_le
      calc
        (1 : ENNReal) ≤ 0 + 1 := by simp
        _ ≤ ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) + 1 := add_le_add hzero le_rfl
    exact le_trans hSle hrhs
  · have hK : 0 ≤ K := le_of_not_gt hKneg
    have hBad_sub : badSet x B K l c ⊆ E ∪ T := by
      intro p hp
      rcases hp with hE | hT
      · exact Or.inl hE
      · rcases hT with ⟨hle, b, hb⟩
        exact Or.inr ⟨hle, 0, b, by simpa using hb⟩
    have hTle : uniformOn (univ : Set Ω) T ≤ ENNReal.ofReal (8 * (B : ℝ) * K / (l / 3) ^ 2) := hc
    have h72eq : ENNReal.ofReal (8 * (B : ℝ) * K / (l / 3) ^ 2) =
        ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) := by
      congr 1
      field_simp [ne_of_gt hl]
      ring
    calc
      uniformOn (univ : Set Ω) (badSet x B K l c) ≤ uniformOn (univ : Set Ω) (E ∪ T) :=
        measure_mono hBad_sub
      _ ≤ uniformOn (univ : Set Ω) E + uniformOn (univ : Set Ω) T := measure_union_le _ _
      _ ≤ uniformOn (univ : Set Ω) E + ENNReal.ofReal (8 * (B : ℝ) * K / (l / 3) ^ 2) :=
        add_le_add le_rfl hTle
      _ = uniformOn (univ : Set Ω) E + ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) := by rw [h72eq]
      _ = ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) + uniformOn (univ : Set Ω) E := add_comm _ _

private lemma smallVarianceError_bad_ordered {n : ℕ} (x : Fin n → ℕ)
    {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) {B : ℕ} {K : ℝ} {l : ℝ}
    (_hl : 0 < l) (hB : (B : ℝ) ≤ l / 3) {σ : Equiv.Perm (Fin n)}
    (hp : l ≤ |smallVarianceError B (arrangedWord x σ) s t|) :
    reversePerm n s (le_trans hst htn) σ ∈ badSet x B K l varianceError ∨
    reversePerm n t htn σ ∈ badSet x B K l varianceError := by
  obtain ⟨a, b_s, b_t, ha, hEa, hdec⟩ :=
    smallVarianceError_decomp x σ hst htn (B := B)
  let Ea : ℝ := if a < s then
    (if arrangedWord x σ a ≤ B then
      varianceTerm (arrangedWord x σ a) (residualGap (arrangedWord x σ) s t a) else 0) else 0
  let Ws : ℝ := windowSum B varianceError
    (arrangedRecords x (reversePerm n s (le_trans hst htn) σ)) 0 b_s
  let Wt : ℝ := windowSum B varianceError
    (arrangedRecords x (reversePerm n t htn σ)) 0 b_t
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
  · by_cases hEs : K < recordExcess (arrangedRecords x (reversePerm n s (le_trans hst htn) σ))
    · exact Or.inl (Or.inl hEs)
    · exact Or.inl (Or.inr ⟨le_of_not_gt hEs, b_s, by simpa [Ws] using hWs⟩)
  · have hWlt : |Ws| < l / 3 := lt_of_not_ge hWs
    have hWt : l / 3 ≤ |Wt| := by linarith
    by_cases hEt : K < recordExcess (arrangedRecords x (reversePerm n t htn σ))
    · exact Or.inr (Or.inl hEt)
    · exact Or.inr (Or.inr ⟨le_of_not_gt hEt, b_t, by simpa [Wt] using hWt⟩)

private lemma smallVarianceError_bad {n : ℕ} (x : Fin n → ℕ)
    {B : ℕ} {K : ℝ} {l : ℝ} (hl : 0 < l) (hB : (B : ℝ) ≤ l / 3)
    {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (h : l ≤ |smallVarianceError B (arrangedWord x σ)
      (min (a : ℕ) (b : ℕ)) (max (a : ℕ) (b : ℕ))|) :
    reversePerm n (a : ℕ) (le_of_lt a.isLt) σ ∈ badSet x B K l varianceError ∨
    reversePerm n (b : ℕ) (le_of_lt b.isLt) σ ∈ badSet x B K l varianceError := by
  have hminle : min (a : ℕ) (b : ℕ) ≤ max (a : ℕ) (b : ℕ) := min_le_max
  have hmaxle : max (a : ℕ) (b : ℕ) ≤ n := le_of_lt (max_lt a.isLt b.isLt)
  have hord := smallVarianceError_bad_ordered (K := K) (l := l) x hminle hmaxle hl hB h
  rcases hord with h1 | h1
  · rcases le_total (a : ℕ) (b : ℕ) with hab | hba
    · rw [reversePerm_congr (min_eq_left hab) _ (le_of_lt a.isLt)] at h1; exact Or.inl h1
    · rw [reversePerm_congr (min_eq_right hba) _ (le_of_lt b.isLt)] at h1; exact Or.inr h1
  · rcases le_total (a : ℕ) (b : ℕ) with hab | hba
    · rw [reversePerm_congr (max_eq_right hab) _ (le_of_lt b.isLt)] at h1; exact Or.inr h1
    · rw [reversePerm_congr (max_eq_left hba) _ (le_of_lt a.isLt)] at h1; exact Or.inl h1

private lemma smallDistanceError_bad_ordered {n : ℕ} (x : Fin n → ℕ)
    {D : ℕ} (hD : 2 ≤ D) (hxD : ∀ i, x i ≤ 1 ∨ D ≤ x i)
    {s t : ℕ} (hst : s ≤ t) (htn : t ≤ n) {B : ℕ} {K : ℝ} {l : ℝ}
    (_hl : 0 < l) (hB : (B : ℝ) ≤ l / 3) {σ : Equiv.Perm (Fin n)}
    (hp : l + K / (2 * ((D : ℝ) - 1)) ≤ |smallDistanceError B (arrangedWord x σ) s t|) :
    reversePerm n s (le_trans hst htn) σ ∈ badSet x B K l distanceError ∨
    reversePerm n t htn σ ∈ badSet x B K l distanceError := by
  let hs : s ≤ n := le_trans hst htn
  obtain ⟨a, b_s, b_t, ha, hEa, hdec⟩ :=
    smallDistanceError_decomp x σ hst htn (B := B)
  let Ea : ℝ := if a < s then
    (if arrangedWord x σ a ≤ B then
      distanceTerm (arrangedWord x σ a) (residualGap (arrangedWord x σ) s t a) else 0) else 0
  let Ws : ℝ := windowSum B distanceError
    (arrangedRecords x (reversePerm n s hs σ)) 0 b_s
  let Wt : ℝ := windowSum B distanceError
    (arrangedRecords x (reversePerm n t htn σ)) 0 b_t
  let Bs : ℝ := windowSum B (fun q => distanceBias q.1)
    (arrangedRecords x (reversePerm n s hs σ)) 0 b_s
  let Bt : ℝ := windowSum B (fun q => distanceBias q.1)
    (arrangedRecords x (reversePerm n t htn σ)) 0 b_t
  have hpabs : l + K / (2 * ((D : ℝ) - 1)) ≤ |Ea + Ws + Wt + Bs + Bt| := by
    simpa [Ea, Ws, Wt, Bs, Bt, hdec] using hp
  by_cases hEs : K < recordExcess (arrangedRecords x (reversePerm n s hs σ))
  · exact Or.inl (Or.inl hEs)
  · by_cases hEt : K < recordExcess (arrangedRecords x (reversePerm n t htn σ))
    · exact Or.inr (Or.inl hEt)
    · have hex_s : recordExcess (arrangedRecords x (reversePerm n s hs σ)) ≤ K :=
        le_of_not_gt hEs
      have hex_t : recordExcess (arrangedRecords x (reversePerm n t htn σ)) ≤ K :=
        le_of_not_gt hEt
      by_cases hDs : ∃ b : ℕ, l / 3 ≤ |windowSum B distanceError
          (arrangedRecords x (reversePerm n s hs σ)) 0 b|
      · exact Or.inl (Or.inr ⟨hex_s, hDs⟩)
      · by_cases hDt : ∃ b : ℕ, l / 3 ≤ |windowSum B distanceError
            (arrangedRecords x (reversePerm n t htn σ)) 0 b|
        · exact Or.inr (Or.inr ⟨hex_t, hDt⟩)
        · exfalso
          have hWs_lt : |Ws| < l / 3 := by
            by_contra hnotlt
            exact hDs ⟨b_s, by simpa [Ws] using le_of_not_gt hnotlt⟩
          have hWt_lt : |Wt| < l / 3 := by
            by_contra hnotlt
            exact hDt ⟨b_t, by simpa [Wt] using le_of_not_gt hnotlt⟩
          have hBs_nonneg : 0 ≤ Bs := by
            dsimp [Bs]
            exact windowSum_distanceBias_nonneg x (reversePerm n s hs σ) B b_s
          have hBt_nonneg : 0 ≤ Bt := by
            dsimp [Bt]
            exact windowSum_distanceBias_nonneg x (reversePerm n t htn σ) B b_t
          have hBs_le : Bs ≤ K / (4 * ((D : ℝ) - 1)) := by
            dsimp [Bs]
            exact windowSum_distanceBias_le x D hD hxD (reversePerm n s hs σ) B b_s hex_s
          have hBt_le : Bt ≤ K / (4 * ((D : ℝ) - 1)) := by
            dsimp [Bt]
            exact windowSum_distanceBias_le x D hD hxD (reversePerm n t htn σ) B b_t hex_t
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

private lemma smallDistanceError_bad {n : ℕ} (x : Fin n → ℕ)
    {D : ℕ} (hD : 2 ≤ D) (hxD : ∀ i, x i ≤ 1 ∨ D ≤ x i)
    {B : ℕ} {K : ℝ} {l : ℝ} (hl : 0 < l) (hB : (B : ℝ) ≤ l / 3)
    {σ : Equiv.Perm (Fin n)} {a b : Fin n}
    (h : l + K / (2 * ((D : ℝ) - 1)) ≤ |smallDistanceError B (arrangedWord x σ)
      (min (a : ℕ) (b : ℕ)) (max (a : ℕ) (b : ℕ))|) :
    reversePerm n (a : ℕ) (le_of_lt a.isLt) σ ∈ badSet x B K l distanceError ∨
    reversePerm n (b : ℕ) (le_of_lt b.isLt) σ ∈ badSet x B K l distanceError := by
  have hminle : min (a : ℕ) (b : ℕ) ≤ max (a : ℕ) (b : ℕ) := min_le_max
  have hmaxle : max (a : ℕ) (b : ℕ) ≤ n := le_of_lt (max_lt a.isLt b.isLt)
  have hord := smallDistanceError_bad_ordered (K := K) (l := l) x hD hxD hminle hmaxle hl hB h
  rcases hord with h1 | h1
  · rcases le_total (a : ℕ) (b : ℕ) with hab | hba
    · rw [reversePerm_congr (min_eq_left hab) _ (le_of_lt a.isLt)] at h1; exact Or.inl h1
    · rw [reversePerm_congr (min_eq_right hba) _ (le_of_lt b.isLt)] at h1; exact Or.inr h1
  · rcases le_total (a : ℕ) (b : ℕ) with hab | hba
    · rw [reversePerm_congr (max_eq_right hab) _ (le_of_lt b.isLt)] at h1; exact Or.inr h1
    · rw [reversePerm_congr (max_eq_left hba) _ (le_of_lt a.isLt)] at h1; exact Or.inl h1

/-- Between two uniform independent positions of a uniform arrangement rotated at any index `q p`, the
variance costs of the small degrees are close to one third of the variations of the residuals. -/
theorem measure_smallVarianceError_rotate_le (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n)
    (q : Equiv.Perm (Fin n) → ℕ) {B : ℕ} (K : ℝ) {l : ℝ} (hl : 0 < l) (hB : (B : ℝ) ≤ l / 3) :
    uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
      {w | l ≤ |smallVarianceError B (arrangedWord x (rotatePerm w.1 (q w.1)))
        (min w.2.1 w.2.2 : Fin n) (max w.2.1 w.2.2 : Fin n)|} ≤
      ENNReal.ofReal (144 * B * K / l ^ 2) + 2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
        {p | K < recordExcess (arrangedRecords x p)} := by
  classical
  have hsum0 : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg (fun i _ => Nat.zero_le _)
  have hn : 0 < n := by omega
  let Bad : Set (Equiv.Perm (Fin n)) := badSet x B K l varianceError
  let E : Set (Equiv.Perm (Fin n)) := {p | K < recordExcess (arrangedRecords x p)}
  have hbad : uniformOn (univ : Set (Equiv.Perm (Fin n))) Bad ≤
      ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) + uniformOn (univ : Set (Equiv.Perm (Fin n))) E := by
    apply measure_badSet_le x hx B K hl varianceError
    simpa using measure_varianceError_le x hx B K (l := l / 3) (by linarith : 0 < l / 3)
  have hrot : uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
      {w | l ≤ |smallVarianceError B (arrangedWord x (rotatePerm w.1 (q w.1)))
        (min w.2.1 w.2.2 : Fin n) (max w.2.1 w.2.2 : Fin n)|} ≤
      2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) Bad := by
    apply uniformOn_rotate_le_of_bad q hn Bad
    intro w hw
    have hw' : l ≤ |smallVarianceError B (arrangedWord x (rotatePerm w.1 (q w.1)))
        (min (w.2.1 : ℕ) (w.2.2 : ℕ)) (max (w.2.1 : ℕ) (w.2.2 : ℕ))| := by
      simpa using hw
    exact smallVarianceError_bad x hl hB hw'
  calc
    uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
        {w | l ≤ |smallVarianceError B (arrangedWord x (rotatePerm w.1 (q w.1)))
          (min w.2.1 w.2.2 : Fin n) (max w.2.1 w.2.2 : Fin n)|}
        ≤ 2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) Bad := hrot
    _ ≤ 2 * (ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) +
          uniformOn (univ : Set (Equiv.Perm (Fin n))) E) := mul_le_mul_right hbad 2
    _ = 2 * ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) +
          2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) E := by rw [mul_add]
    _ = ENNReal.ofReal (144 * B * K / l ^ 2) +
          2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) E := by
      congr 1
      rw [show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by simp,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

/-- The same for the distance costs, if all the degrees larger than `1` are at least `D`. -/
theorem measure_smallDistanceError_rotate_le (x : Fin n → ℕ) (hx : ∑ i, x i + 1 = n)
    (q : Equiv.Perm (Fin n) → ℕ) {B D : ℕ} (hD : 2 ≤ D) (hxD : ∀ i, x i ≤ 1 ∨ D ≤ x i) (K : ℝ) {l : ℝ}
    (hl : 0 < l) (hB : (B : ℝ) ≤ l / 3) :
    uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
      {w | l + K / (2 * (D - 1)) ≤ |smallDistanceError B (arrangedWord x (rotatePerm w.1 (q w.1)))
        (min w.2.1 w.2.2 : Fin n) (max w.2.1 w.2.2 : Fin n)|} ≤
      ENNReal.ofReal (144 * B * K / l ^ 2) + 2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
        {p | K < recordExcess (arrangedRecords x p)} := by
  classical
  have hsum0 : 0 ≤ ∑ i : Fin n, x i := Finset.sum_nonneg (fun i _ => Nat.zero_le _)
  have hn : 0 < n := by omega
  let Bad : Set (Equiv.Perm (Fin n)) := badSet x B K l distanceError
  let E : Set (Equiv.Perm (Fin n)) := {p | K < recordExcess (arrangedRecords x p)}
  have hbad : uniformOn (univ : Set (Equiv.Perm (Fin n))) Bad ≤
      ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) + uniformOn (univ : Set (Equiv.Perm (Fin n))) E := by
    apply measure_badSet_le x hx B K hl distanceError
    simpa using measure_distanceError_le x hx B K (l := l / 3) (by linarith : 0 < l / 3)
  have hrot : uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
      {w | l + K / (2 * (D - 1)) ≤ |smallDistanceError B (arrangedWord x (rotatePerm w.1 (q w.1)))
        (min w.2.1 w.2.2 : Fin n) (max w.2.1 w.2.2 : Fin n)|} ≤
      2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) Bad := by
    apply uniformOn_rotate_le_of_bad q hn Bad
    intro w hw
    have hw' : l + K / (2 * ((D : ℝ) - 1)) ≤
        |smallDistanceError B (arrangedWord x (rotatePerm w.1 (q w.1)))
          (min (w.2.1 : ℕ) (w.2.2 : ℕ)) (max (w.2.1 : ℕ) (w.2.2 : ℕ))| := by
      simpa using hw
    exact smallDistanceError_bad x hD hxD hl hB hw'
  calc
    uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
        {w | l + K / (2 * (D - 1)) ≤ |smallDistanceError B (arrangedWord x (rotatePerm w.1 (q w.1)))
          (min w.2.1 w.2.2 : Fin n) (max w.2.1 w.2.2 : Fin n)|}
        ≤ 2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) Bad := hrot
    _ ≤ 2 * (ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) +
          uniformOn (univ : Set (Equiv.Perm (Fin n))) E) := mul_le_mul_right hbad 2
    _ = 2 * ENNReal.ofReal (72 * (B : ℝ) * K / l ^ 2) +
          2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) E := by rw [mul_add]
    _ = ENNReal.ofReal (144 * B * K / l ^ 2) +
          2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) E := by
      congr 1
      rw [show (2 : ENNReal) = ENNReal.ofReal (2 : ℝ) by simp,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      ring

end LevyMaps
