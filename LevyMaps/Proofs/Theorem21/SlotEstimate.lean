module

public import LevyMaps.Proofs.Theorem21.SmallDegrees
public import LevyMaps.Proofs.Theorem21.RecordHeight
public import LevyMaps.Proofs.Theorem21.SlotWindows

/-!
# The slot estimate along records
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open BGW.Skorokhod.ExchangeableBlockBridge
open scoped unitInterval NNReal ENNReal Classical


private lemma uniformOn_real_finset_eq {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype α] [DecidableEq α] (S : Finset α) :
    (uniformOn (univ : Set α)).real (S : Set α) =
      (S.card : ℝ) / (Fintype.card α : ℝ) := by
  rw [Measure.real]
  have hμ : uniformOn (univ : Set α) (S : Set α) =
      (S.card : ENNReal) / (Fintype.card α : ENNReal) := by
    have h := uniformOn_apply_finset (s := (Finset.univ : Finset α)) (t := S)
    simpa [Finset.card_univ] using h
  rw [hμ, ENNReal.toReal_div]
  simp

private lemma list_map_cast_sub_one_aux (l : List ℕ) :
    List.map (fun k : ℤ => k - 1) (List.flatMap (fun a : ℕ => [(a : ℤ)]) l) =
      l.map (fun k : ℕ => (k : ℤ) - 1) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private lemma int_cast_sum_sub_one (l : List ℕ) :
    ((((l.map fun k : ℕ => (k : ℤ) - 1).sum : ℤ)) : ℝ) =
      ((l.map fun k : ℕ => (k : ℝ) - 1).sum) := by
  induction l with
  | nil => simp
  | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_sub,
        Int.cast_natCast, Int.cast_one]
      rw [ih]

private lemma list_sum_snd_cast (l : List (ℕ × ℕ)) :
    ((l.map fun q => (q.2 : ℝ)).sum) =
      (((l.map fun q => (q.2 : ℤ)).sum : ℤ) : ℝ) := by
  induction l with
  | nil => simp
  | cons q l ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_natCast]
      rw [ih]

private lemma shuffledPrefix_eq_sum_fin {m k : ℕ} (hk : k ≤ m) (a : Fin m → ℝ)
    (p : Equiv.Perm (Fin m)) :
    shuffledPrefix a p k = ∑ i : Fin k, a (p ⟨i.val, i.isLt.trans_le hk⟩) := by
  classical
  unfold shuffledPrefix
  symm
  refine Finset.sum_bij (fun i _ => (⟨i.val, i.isLt.trans_le hk⟩ : Fin m))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
    (fun i _ j _ h => Fin.ext (by simpa using congrArg Fin.val h))
    (fun i hi => ?_) (fun i _ => rfl)
  refine ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, ?_⟩
  exact Fin.ext rfl

private lemma sum_take_ofFn_sub_one {m j : ℕ} (hj : j ≤ m) (f : Fin m → ℕ) :
    (((List.ofFn f).take j).map fun k : ℕ => (k : ℝ) - 1).sum =
      ∑ i : Fin j, ((f ⟨i.val, i.isLt.trans_le hj⟩ : ℝ) - 1) := by
  have hlist : ((List.ofFn f).take j).map (fun k : ℕ => (k : ℝ) - 1) =
      List.ofFn (fun i : Fin j => ((f ⟨i.val, i.isLt.trans_le hj⟩ : ℝ) - 1)) := by
    apply List.ext_getElem
    · simp [hj]
    · intro i hi1 hi2
      simp [List.getElem_take, List.getElem_ofFn]
  rw [hlist, List.sum_ofFn]

private lemma windowSum_prefix_eq {α : Type*} (B : ℕ) (c : ℕ × ℕ → ℝ)
    (f : α → ℕ × ℕ) (l : List α) {h H i j : ℕ} (hhH : h ≤ H) :
    windowSum B c ((l.take h).map f) i j =
      windowSum B c ((l.take H).map f) i (min j h) := by
  unfold windowSum
  have hpre : (l.take h).take j = (l.take H).take (min j h) := by
    rw [List.take_take, List.take_take]
    rw [Nat.min_eq_left (le_trans (Nat.min_le_right j h) hhH)]
  have htake : ((l.take h).map f).take j = ((l.take H).map f).take (min j h) := by
    rw [← List.map_take, ← List.map_take, hpre]
  rw [htake]

private lemma smallDegreeEnergy_sup {m : ℕ} (x : Fin m → ℕ) :
    smallDegreeEnergy (Finset.univ.sup x) x =
      ∑ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1) := by
  unfold smallDegreeEnergy
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  have hle : x i ≤ Finset.univ.sup x := Finset.le_sup (Finset.mem_univ i)
  simp [hle]

private lemma card_slot {m : ℕ} (x : Fin m → ℕ) :
    Fintype.card (Slot x) = ∑ i, x i := by
  rw [Fintype.card_sigma]
  simp

private lemma energy_le_sq_sum {m : ℕ} (x : Fin m → ℕ) :
    smallDegreeEnergy (Finset.univ.sup x) x ≤ (∑ i, (x i : ℝ)) ^ 2 := by
  rw [smallDegreeEnergy_sup]
  calc
    ∑ i : Fin m, (x i : ℝ) * ((x i : ℝ) - 1) ≤ ∑ i : Fin m, (x i : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      have hx0 : (0 : ℝ) ≤ (x i : ℝ) := Nat.cast_nonneg _
      nlinarith
    _ ≤ (∑ i : Fin m, (x i : ℝ)) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => Nat.cast_nonneg _)

private lemma measure_recordExcess_le {c C η : ℝ} (hc : 0 < c) (hcC : c ≤ C) (hη : 0 < η) :
    ∃ K R : ℝ, 0 < K ∧ 1 ≤ R ∧
      ∀ (m : ℕ) (x : Fin m → ℕ) (r : ℝ), R ≤ r →
        (∑ i, x i) + 1 = m →
        c * r^2 ≤ smallDegreeEnergy (Finset.univ.sup x) x →
        smallDegreeEnergy (Finset.univ.sup x) x ≤ C * r^2 →
        (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
          {p | K * r < recordExcess (arrangedRecords x p)} ≤ η := by
  let K : ℝ := max 1 (Real.sqrt (64 * (C + 1) / η))
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K, 1, hKpos, le_rfl, ?_⟩
  intro m x r hr hx hlow hupp
  have hr1 : 1 ≤ r := hr
  have hrpos : 0 < r := by linarith
  have hmpos : 0 < m := by
    have := Nat.zero_le (∑ i, x i)
    omega
  have hmRpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hsumx : ∑ i, (x i : ℝ) = (m : ℝ) - 1 := by
    have hxR : (∑ i, (x i : ℝ)) + 1 = (m : ℝ) := by exact_mod_cast hx
    linarith
  let d : ℝ := 1 / (m : ℝ)
  have hdpos : 0 < d := by dsimp [d]; positivity
  let b : Fin m → ℝ := fun i => (x i : ℝ) - 1
  let a : Fin m → ℝ := fun i => b i + d
  let Q : ℝ := ∑ i, a i ^ 2
  have hsum_b : ∑ i, b i = -1 := by
    dsimp [b]
    rw [Finset.sum_sub_distrib, hsumx]
    simp
  have hsum_b2 : ∑ i, b i ^ 2 = (∑ i, (x i : ℝ) * ((x i : ℝ) - 1)) + 1 := by
    calc
      ∑ i, b i ^ 2 = ∑ i, ((x i : ℝ) * ((x i : ℝ) - 1) - b i) := by
        apply Finset.sum_congr rfl
        intro i _
        dsimp [b]
        ring
      _ = (∑ i, (x i : ℝ) * ((x i : ℝ) - 1)) - ∑ i, b i := by rw [Finset.sum_sub_distrib]
      _ = _ := by rw [hsum_b]; ring
  have hQ_eq : Q = ∑ i, b i ^ 2 + 2 * d * ∑ i, b i + (m : ℝ) * d ^ 2 := by
    dsimp [Q, a]
    calc
      ∑ i, (b i + d) ^ 2 = ∑ i, (b i ^ 2 + 2 * d * b i + d ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ∑ i, b i ^ 2 + ∑ i, (2 * d * b i) + ∑ i, d ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = ∑ i, b i ^ 2 + 2 * d * ∑ i, b i + (m : ℝ) * d ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hmd : (m : ℝ) * d ^ 2 = d := by
    dsimp [d]
    field_simp [hmRpos.ne']
  have hQ_le : Q ≤ (∑ i, (x i : ℝ) * ((x i : ℝ) - 1)) + 1 := by
    rw [hQ_eq, hsum_b, hsum_b2, hmd]
    linarith [hdpos]
  have hEeq : smallDegreeEnergy (Finset.univ.sup x) x =
      ∑ i, (x i : ℝ) * ((x i : ℝ) - 1) := smallDegreeEnergy_sup x
  have hE_le : (∑ i, (x i : ℝ) * ((x i : ℝ) - 1)) ≤ C * r ^ 2 := by
    rw [← hEeq]
    exact hupp
  have hQ_bound : Q ≤ (C + 1) * r ^ 2 := by
    have h1 : Q ≤ C * r ^ 2 + 1 := by linarith
    have hr2 : 1 ≤ r ^ 2 := by nlinarith [hr1]
    nlinarith
  have hsum_a : ∑ i, a i = 0 := by
    dsimp [a]
    rw [Finset.sum_add_distrib, hsum_b, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hmd1 : (m : ℝ) * d = 1 := by dsimp [d]; field_simp [hmRpos.ne']
    rw [hmd1]
    ring
  let t : ℝ := K * r / 2
  have htpos : 0 < t := by dsimp [t]; positivity
  let Bbad : Finset (Equiv.Perm (Fin m)) := badPrefixes a t m
  have hhalf := shuffledPrefix_firstHalf_bound a hsum_a htpos
  have hdouble := badPrefixes_card_le_twice_half a hsum_a t
  have hdoubleR : (Bbad.card : ℝ) ≤ 2 * ((badPrefixes a t (m / 2)).card : ℝ) := by
    dsimp [Bbad]
    exact_mod_cast hdouble
  have hcard : t ^ 2 * (Bbad.card : ℝ) ≤
      4 * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * Q := by
    have h1 := mul_le_mul_of_nonneg_left hdoubleR (sq_nonneg t)
    calc
      t ^ 2 * (Bbad.card : ℝ) ≤
          t ^ 2 * (2 * ((badPrefixes a t (m / 2)).card : ℝ)) := h1
      _ = 2 * (t ^ 2 * ((badPrefixes a t (m / 2)).card : ℝ)) := by ring
      _ ≤ 2 * (2 * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * Q) := by
        have := mul_le_mul_of_nonneg_left hhalf (by norm_num : (0 : ℝ) ≤ 2)
        linarith
      _ = 4 * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * Q := by ring
  have hprob_bad : (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
        (Bbad : Set (Equiv.Perm (Fin m))) ≤ 4 * Q / t ^ 2 := by
    rw [uniformOn_real_finset_eq Bbad]
    have hNpos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin m)⟩
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
    rw [div_le_div_iff₀ hNpos ht2]
    calc
      (Bbad.card : ℝ) * t ^ 2 = t ^ 2 * (Bbad.card : ℝ) := by ring
      _ ≤ 4 * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) * Q := hcard
      _ = (4 * Q) * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by ring
  have hprob_bad_bound : (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
        (Bbad : Set (Equiv.Perm (Fin m))) ≤ 16 * (C + 1) / K ^ 2 := by
    have hK2pos : 0 < K ^ 2 := sq_pos_of_pos hKpos
    have hr2pos : 0 < r ^ 2 := sq_pos_of_pos hrpos
    have hden : 0 < K ^ 2 * r ^ 2 := mul_pos hK2pos hr2pos
    have ht_eq : t ^ 2 = (K ^ 2 * r ^ 2) / 4 := by dsimp [t]; ring
    have h1 := hprob_bad
    rw [ht_eq] at h1
    have hstep : 4 * Q / ((K ^ 2 * r ^ 2) / 4) = 16 * (Q / (K ^ 2 * r ^ 2)) := by
      field_simp [hden.ne']
      ring
    rw [hstep] at h1
    have hQ_div : Q / (K ^ 2 * r ^ 2) ≤ (C + 1) / K ^ 2 := by
      rw [div_le_div_iff₀ hden hK2pos]
      calc
        Q * K ^ 2 ≤ ((C + 1) * r ^ 2) * K ^ 2 :=
          mul_le_mul_of_nonneg_right hQ_bound (sq_nonneg K)
        _ = (C + 1) * (K ^ 2 * r ^ 2) := by ring
    calc
      (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
          (Bbad : Set (Equiv.Perm (Fin m)))
          ≤ 16 * (Q / (K ^ 2 * r ^ 2)) := h1
      _ ≤ 16 * ((C + 1) / K ^ 2) := mul_le_mul_of_nonneg_left hQ_div (by norm_num)
      _ = 16 * (C + 1) / K ^ 2 := by ring
  have hsubset : {p : Equiv.Perm (Fin m) |
        K * r < 2 * ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum} ⊆
      (Bbad : Set (Equiv.Perm (Fin m))) := by
    intro p hp
    change p ∈ badPrefixes a t m
    rw [badPrefixes, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    let Lp : List ℕ := List.ofFn fun i => x (p i)
    obtain ⟨j, hjlen, hsumZ⟩ := exists_sum_recordRanks_eq Lp
    have hjle : j ≤ m := by simpa [Lp] using hjlen
    have hsumR : ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum =
        ((Lp.take j).map fun k : ℕ => (k : ℝ) - 1).sum := by
      have hreal : ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum =
          ((((recordRanks 0 Lp).map fun q => (q.2 : ℤ)).sum : ℤ) : ℝ) := by
        dsimp [arrangedRecords, Lp]
        rw [list_sum_snd_cast]
      have hsumZ' : (((recordRanks 0 Lp).map fun q => (q.2 : ℤ)).sum : ℤ) =
          ((Lp.take j).map fun k : ℕ => (k : ℤ) - 1).sum := by
        simpa only [List.bind_eq_flatMap, List.pure_def, list_map_cast_sub_one_aux] using hsumZ
      calc
        ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum
            = ((((recordRanks 0 Lp).map fun q => (q.2 : ℤ)).sum : ℤ) : ℝ) := hreal
        _ = ((((Lp.take j).map fun k : ℕ => (k : ℤ) - 1).sum : ℤ) : ℝ) := by rw [hsumZ']
        _ = ((Lp.take j).map fun k : ℕ => (k : ℝ) - 1).sum := int_cast_sum_sub_one _
    have hwalk : ((Lp.take j).map fun k : ℕ => (k : ℝ) - 1).sum =
        shuffledPrefix b p j := by
      rw [shuffledPrefix_eq_sum_fin hjle b p]
      simpa [Lp, b] using sum_take_ofFn_sub_one hjle (fun i => x (p i))
    have hcenter : shuffledPrefix a p j = shuffledPrefix b p j + (j : ℝ) * d := by
      dsimp [a]
      rw [shuffledPrefix_eq_sum_fin hjle (fun i => b i + d) p,
        shuffledPrefix_eq_sum_fin hjle b p]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      simp [nsmul_eq_mul]
    have hW : K * r < 2 * shuffledPrefix b p j := by
      simp only [Set.mem_ofPred_eq] at hp
      rw [hsumR, hwalk] at hp
      exact hp
    have hAshift : t < shuffledPrefix a p j := by
      rw [hcenter]
      dsimp [t] at hW ⊢
      have hjd : 0 ≤ (j : ℝ) * d := mul_nonneg (Nat.cast_nonneg j) hdpos.le
      linarith
    refine ⟨⟨j, Nat.lt_succ_of_le hjle⟩, hjle, ?_⟩
    exact le_trans hAshift.le (le_abs_self _)
  have hrec_real : (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
        {p | K * r < recordExcess (arrangedRecords x p)} ≤
      2 * (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
        {p | K * r < 2 * ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum} := by
    have henn := measure_lt_recordExcess_le x hx (K * r)
    have hfin : 2 * uniformOn (univ : Set (Equiv.Perm (Fin m)))
        {p | K * r < 2 * ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum} ≠ ⊤ :=
      ENNReal.mul_ne_top (by norm_num) (measure_ne_top _ _)
    have h := ENNReal.toReal_mono hfin henn
    simpa [Measure.real, ENNReal.toReal_mul] using h
  have hsecond : (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
        {p | K * r < 2 * ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum} ≤
      16 * (C + 1) / K ^ 2 := by
    exact (measureReal_mono hsubset (measure_ne_top _ _)).trans hprob_bad_bound
  have hxval_nonneg : 0 ≤ 64 * (C + 1) / η := by
    have hCpos : 0 < C := lt_of_lt_of_le hc hcC
    positivity
  have hKsq : 64 * (C + 1) / η ≤ K ^ 2 := by
    have hKge : Real.sqrt (64 * (C + 1) / η) ≤ K := le_max_right _ _
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hKge 2
    rwa [Real.sq_sqrt hxval_nonneg] at hsq
  have hK2pos : 0 < K ^ 2 := sq_pos_of_pos hKpos
  have hbound : 32 * (C + 1) / K ^ 2 ≤ η := by
    rw [div_le_iff₀ hK2pos]
    have h := mul_le_mul_of_nonneg_left hKsq hη.le
    have hsimp : η * (64 * (C + 1) / η) = 64 * (C + 1) := by
      field_simp [hη.ne']
    rw [hsimp] at h
    have hCnonneg : 0 ≤ C + 1 := by
      have hCpos : 0 < C := lt_of_lt_of_le hc hcC
      linarith
    nlinarith
  calc
    (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
        {p | K * r < recordExcess (arrangedRecords x p)}
        ≤ 2 * (uniformOn (univ : Set (Equiv.Perm (Fin m)))).real
          {p | K * r < 2 * ((arrangedRecords x p).map fun q => (q.2 : ℝ)).sum} := hrec_real
    _ ≤ 2 * (16 * (C + 1) / K ^ 2) := by gcongr
    _ = 32 * (C + 1) / K ^ 2 := by ring
    _ ≤ η := hbound

/-- Uniformly in the row, the sums of the slot errors over all windows of records are small. -/
theorem measure_record_slotError_le
    {a c C δ η : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hcC : c ≤ C)
    (hδ : 0 < δ) (hη : 0 < η) :
    ∃ ε₀ τ R : ℝ, 0 < ε₀ ∧ 0 < τ ∧ 1 ≤ R ∧
      ∀ (m : ℕ) (x : Fin m → ℕ) (r : ℝ) (B : ℕ), R ≤ r →
        (∑ i, x i) + 1 = m →
        c * r^2 ≤ smallDegreeEnergy (Finset.univ.sup x) x →
        smallDegreeEnergy (Finset.univ.sup x) x ≤ C * r^2 →
        (B : ℝ) ≤ ε₀ * r → |smallSlotBias a B x| ≤ τ * r^2 →
        uniformOn (univ : Set (Equiv.Perm (Fin m)))
          {p | ∃ i j : ℕ, δ * r < |windowSum B (slotError a) (arrangedRecords x p) i j|} ≤
          ENNReal.ofReal η := by
  classical
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨A, R1, hApos, hR1, hlen⟩ := measure_lt_length_slotRecords_le hc hcC hη3
  obtain ⟨K, R2, hKpos, hR2, hexc⟩ := measure_recordExcess_le hc hcC hη3
  let M : ℝ := (A + 2 / Real.sqrt c) * (1 + K)
  have hMpos : 0 < M := by
    have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    dsimp [M]
    positivity
  let η' : ℝ := η / (3 * M)
  have hη'pos : 0 < η' := by
    dsimp [η']
    positivity
  obtain ⟨ε₀, τ, R3, hε₀, hτ, hR3, hwin⟩ :=
    slotProb_window_le ha hApos hc hcC hδ hη'pos
  refine ⟨ε₀, τ, max R1 (max R2 R3), hε₀, hτ, ?_, ?_⟩
  · exact le_trans hR1 (le_max_left _ _)
  intro m x r B hrR hx hlow hupp hB hbias
  have hR1le : R1 ≤ r := le_trans (le_max_left _ _) hrR
  have hmax23le : max R2 R3 ≤ r := le_trans (le_max_right _ _) hrR
  have hR2le : R2 ≤ r := le_trans (le_max_left _ _) hmax23le
  have hR3le : R3 ≤ r := le_trans (le_max_right _ _) hmax23le
  have hr1 : 1 ≤ r := le_trans hR1 hR1le
  have hrpos : 0 < r := by linarith
  have hmpos : 0 < m := by
    have := Nat.zero_le (∑ i, x i)
    omega
  have hmRpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hmpos
  have hEpos : 0 < smallDegreeEnergy (Finset.univ.sup x) x := by
    have hcr : 0 < c * r ^ 2 := by positivity
    linarith
  let N : ℕ := ∑ i, x i
  let H : ℕ := min N ⌊A * (m : ℝ) / r + 1⌋₊
  have hHN : H ≤ N := Nat.min_le_left _ _
  have hHfloor : H ≤ ⌊A * (m : ℝ) / r + 1⌋₊ := Nat.min_le_right _ _
  have hboundarg_nonneg : 0 ≤ A * (m : ℝ) / r + 1 := by positivity
  have hHbound : (H : ℝ) ≤ A * (m : ℝ) / r + 1 :=
    le_trans (by exact_mod_cast hHfloor) (Nat.floor_le hboundarg_nonneg)
  have hN_sqrt : Real.sqrt c * r ≤ (N : ℝ) := by
    have hE_le_Nsq : smallDegreeEnergy (Finset.univ.sup x) x ≤ (N : ℝ) ^ 2 := by
      calc
        smallDegreeEnergy (Finset.univ.sup x) x ≤ (∑ i, (x i : ℝ)) ^ 2 :=
          energy_le_sq_sum x
        _ = (N : ℝ) ^ 2 := by dsimp [N]; push_cast; rfl
    have hsq : (Real.sqrt c * r) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc.le]
      exact le_trans hlow hE_le_Nsq
    calc
      Real.sqrt c * r = Real.sqrt ((Real.sqrt c * r) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg c) hrpos.le)).symm
      _ ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (N : ℝ) := Real.sqrt_sq (Nat.cast_nonneg N)
  have hm_ge_sqrt : Real.sqrt c * r ≤ (m : ℝ) := by
    have hNm : (N : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hx
    linarith
  have hfactor : ((H : ℝ) + 1) * (1 + K * r) / (m : ℝ) ≤ M := by
    have hs_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
    have hH1 : (H : ℝ) + 1 ≤ A * (m : ℝ) / r + 2 := by linarith
    have hdiv1 : ((H : ℝ) + 1) / (m : ℝ) ≤ A / r + 2 / (Real.sqrt c * r) := by
      calc
        ((H : ℝ) + 1) / (m : ℝ)
            ≤ (A * (m : ℝ) / r + 2) / (m : ℝ) :=
              div_le_div_of_nonneg_right hH1 hmRpos.le
        _ = A / r + 2 / (m : ℝ) := by field_simp [hmRpos.ne', hrpos.ne']
        _ ≤ A / r + 2 / (Real.sqrt c * r) := by
              have h2 : 2 / (m : ℝ) ≤ 2 / (Real.sqrt c * r) := by
                apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
                exact hm_ge_sqrt
              linarith
    have hdiv2 : ((H : ℝ) + 1) / (m : ℝ) ≤ (A + 2 / Real.sqrt c) / r := by
      have hEq : A / r + 2 / (Real.sqrt c * r) = (A + 2 / Real.sqrt c) / r := by
        field_simp [hrpos.ne', hs_pos.ne']
      linarith
    have h1Kr_nonneg : 0 ≤ 1 + K * r := by positivity
    calc
      ((H : ℝ) + 1) * (1 + K * r) / (m : ℝ)
          = (((H : ℝ) + 1) / (m : ℝ)) * (1 + K * r) := by ring
      _ ≤ ((A + 2 / Real.sqrt c) / r) * (1 + K * r) :=
            mul_le_mul_of_nonneg_right hdiv2 h1Kr_nonneg
      _ = (A + 2 / Real.sqrt c) * (1 / r + K) := by
            field_simp [hrpos.ne']
      _ ≤ (A + 2 / Real.sqrt c) * (1 + K) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ A + 2 / Real.sqrt c)
            have h1r : 1 / r ≤ 1 := by
              rw [div_le_one hrpos]
              exact hr1
            linarith
      _ = M := rfl
  let Erec : Set (Equiv.Perm (Fin m)) :=
    {p | ∃ i j : ℕ, δ * r < |windowSum B (slotError a) (arrangedRecords x p) i j|}
  let Elen : Set (Equiv.Perm (Fin m)) :=
    {p | A * (m : ℝ) / r + 1 < (slotRecords x 0 (List.ofFn p)).length}
  let Eexc : Set (Equiv.Perm (Fin m)) :=
    {p | K * r < recordExcess (arrangedRecords x p)}
  let Egood : Set (Equiv.Perm (Fin m)) :=
    {p | (slotRecords x 0 (List.ofFn p)).length ≤ H ∧
      recordExcess (arrangedRecords x p) ≤ K * r ∧
      ∃ i j : ℕ, δ * r < |windowSum B (slotError a) (arrangedRecords x p) i j|}
  let μ : Measure (Equiv.Perm (Fin m)) := uniformOn (univ : Set (Equiv.Perm (Fin m)))
  have hErec_sub : Erec ⊆ Elen ∪ Eexc ∪ Egood := by
    intro p hp
    by_cases hlenbad : p ∈ Elen
    · exact Or.inl (Or.inl hlenbad)
    · by_cases hexcbad : p ∈ Eexc
      · exact Or.inl (Or.inr hexcbad)
      · refine Or.inr ?_
        have hlen_le_real :
            ((slotRecords x 0 (List.ofFn p)).length : ℝ) ≤ A * (m : ℝ) / r + 1 := by
          exact le_of_not_gt (by simpa [Elen] using hlenbad)
        have hlen_le_floor :
            (slotRecords x 0 (List.ofFn p)).length ≤ ⌊A * (m : ℝ) / r + 1⌋₊ :=
          Nat.le_floor hlen_le_real
        have hlen_le_N : (slotRecords x 0 (List.ofFn p)).length ≤ N := by
          simpa [N] using (length_slotRecords_le x p).2
        have hlenH : (slotRecords x 0 (List.ofFn p)).length ≤ H :=
          le_min hlen_le_N hlen_le_floor
        have hexc_le : recordExcess (arrangedRecords x p) ≤ K * r := by
          exact le_of_not_gt (by simpa [Eexc] using hexcbad)
        exact ⟨hlenH, hexc_le, hp⟩
  have hrealErec : μ.real Erec ≤ μ.real Elen + μ.real Eexc + μ.real Egood := by
    calc
      μ.real Erec ≤ μ.real (Elen ∪ Eexc ∪ Egood) :=
        measureReal_mono hErec_sub (measure_ne_top _ _)
      _ ≤ μ.real (Elen ∪ Eexc) + μ.real Egood := measureReal_union_le _ _
      _ ≤ (μ.real Elen + μ.real Eexc) + μ.real Egood := by
        have hunion : μ.real (Elen ∪ Eexc) ≤ μ.real Elen + μ.real Eexc :=
          measureReal_union_le _ _
        linarith
  have hElen_le : μ.real Elen ≤ η / 3 := by
    have h := hlen m x r hR1le hx hlow hupp
    simpa [μ, Elen] using h
  have hEexc_le : μ.real Eexc ≤ η / 3 := by
    have h := hexc m x r hR2le hx hlow hupp
    simpa [μ, Eexc] using h
  let pairMap : Fin m × ℕ → ℕ × ℕ := fun q => (x q.1, q.2)
  have hexcess_eq : ∀ L : List (Fin m × ℕ),
      recordExcess (L.map pairMap) = ((L.map fun q => (x q.1 : ℝ) - 1).sum) := by
    intro L
    unfold recordExcess
    simp [pairMap, List.map_map, Function.comp_def]
  let EH : Set (SlotOrder x) :=
    {s | ∃ i j : ℕ, δ * r < |windowSum B (slotError a)
      ((slotPrefix s H).map pairMap) i j|}
  let Gh : ℕ → Set (Equiv.Perm (Fin m)) := fun h =>
    {p | (slotRecords x 0 (List.ofFn p)).length = h ∧
      recordExcess (arrangedRecords x p) ≤ K * r ∧
      ∃ i j : ℕ, δ * r < |windowSum B (slotError a) (arrangedRecords x p) i j|}
  have hGh : ∀ h ∈ Finset.range (H + 1),
      μ.real (Gh h) ≤ ((1 + K * r) / (m : ℝ)) * slotProb x EH := by
    intro h hh
    have hhH : h ≤ H := Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
    have hhN : h ≤ ∑ i, x i := le_trans hhH (by simpa [N] using hHN)
    let A_h : Set (List (Fin m × ℕ)) :=
      {L | (∃ i j : ℕ, δ * r < |windowSum B (slotError a) (L.map pairMap) i j|) ∧
        recordExcess (L.map pairMap) ≤ K * r}
    have hGh_eq : Gh h =
        {p : Equiv.Perm (Fin m) | slotRecords x 0 (List.ofFn p) ∈ A_h ∧
          (slotRecords x 0 (List.ofFn p)).length = h} := by
      ext p
      simp only [Gh, A_h, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hlen, hex, ⟨i, j, hw⟩⟩
        refine ⟨⟨⟨i, j, ?_⟩, ?_⟩, hlen⟩
        · simpa [pairMap, map_slotRecords_eq_arrangedRecords x p] using hw
        · simpa [pairMap, map_slotRecords_eq_arrangedRecords x p] using hex
      · rintro ⟨⟨⟨i, j, hw⟩, hex⟩, hlen⟩
        refine ⟨hlen, ?_, ⟨i, j, ?_⟩⟩
        · simpa [pairMap, map_slotRecords_eq_arrangedRecords x p] using hex
        · simpa [pairMap, map_slotRecords_eq_arrangedRecords x p] using hw
    have hmemEH : ∀ s : SlotOrder x,
        ((slotPrefix s h).map Prod.fst).Nodup ∧ slotPrefix s h ∈ A_h → s ∈ EH := by
      intro s hP
      obtain ⟨hnd, hmem⟩ := hP
      obtain ⟨⟨i, j, hw⟩, hex⟩ := hmem
      let ls : List (Fin m × ℕ) := List.ofFn fun i => ((s i).1, ((s i).2 : ℕ))
      have hw' : δ * r < |windowSum B (slotError a) ((ls.take h).map pairMap) i j| := by
        simpa [ls, slotPrefix] using hw
      have hwin := windowSum_prefix_eq (B := B) (c := slotError a) (f := pairMap)
        (l := ls) (h := h) (H := H) (i := i) (j := j) hhH
      have hwH : δ * r <
          |windowSum B (slotError a) ((ls.take H).map pairMap) i (min j h)| := by
        rw [← hwin]
        exact hw'
      refine ⟨i, min j h, ?_⟩
      simpa [ls, slotPrefix] using hwH
    rw [hGh_eq, slotRecords_law x hx h hhN A_h]
    have hNonempty : Nonempty (SlotOrder x) :=
      ⟨(Fintype.equivFinOfCardEq (card_slot x)).symm⟩
    have hNpos : (0 : ℝ) < (Nat.card (SlotOrder x) : ℝ) := by
      have hpos : 0 < Nat.card (SlotOrder x) :=
        Nat.card_pos_iff.mpr ⟨hNonempty, inferInstance⟩
      exact_mod_cast hpos
    unfold slotProb
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hNpos]
    have htarget_le :
        (∑ s : SlotOrder x,
          if ((slotPrefix s h).map Prod.fst).Nodup ∧ slotPrefix s h ∈ A_h then
            (1 + ((slotPrefix s h).map fun q => (x q.1 : ℝ) - 1).sum) / (m : ℝ) else 0) ≤
        ((1 + K * r) / (m : ℝ)) * (Nat.card EH : ℝ) := by
      calc
        _ ≤ ∑ s : SlotOrder x,
            ((1 + K * r) / (m : ℝ)) * (if s ∈ EH then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro s _
          by_cases hP : ((slotPrefix s h).map Prod.fst).Nodup ∧ slotPrefix s h ∈ A_h
          · have hsEH : s ∈ EH := hmemEH s hP
            have hsum : ((slotPrefix s h).map fun q => (x q.1 : ℝ) - 1).sum ≤ K * r := by
              rw [← hexcess_eq (slotPrefix s h)]
              exact hP.2.2
            simp [hP, hsEH]
            apply div_le_div_of_nonneg_right ?_ hmRpos.le
            linarith
          · simp only [hP, ↓reduceIte]
            apply mul_nonneg
            · positivity
            · split_ifs <;> norm_num
        _ = ((1 + K * r) / (m : ℝ)) *
            ∑ s : SlotOrder x, (if s ∈ EH then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
        _ = ((1 + K * r) / (m : ℝ)) * (Nat.card EH : ℝ) := by
          congr 1
          have hcardEH : Nat.card EH =
              (Finset.univ.filter fun s : SlotOrder x => s ∈ EH).card := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [hcardEH, ← Finset.sum_filter]
          simp
    convert htarget_le using 2
    exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)
  have hslot_le : slotProb x EH ≤ η' := by
    have h := hwin m x r B H hR3le hx hlow hupp hB hbias hHbound hHN
    simpa [EH, pairMap] using h
  have hEgood_le : μ.real Egood ≤ η / 3 := by
    have hsub : Egood ⊆ ⋃ h ∈ Finset.range (H + 1), Gh h := by
      intro p hp
      simp only [Egood, Set.mem_ofPred_eq] at hp
      obtain ⟨hlen, hex, hw⟩ := hp
      simp only [Set.mem_iUnion]
      refine ⟨(slotRecords x 0 (List.ofFn p)).length, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · exact ⟨rfl, hex, hw⟩
    have hslot_nonneg : 0 ≤ slotProb x EH := by
      unfold slotProb
      positivity
    calc
      μ.real Egood ≤ ∑ h ∈ Finset.range (H + 1), μ.real (Gh h) :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le _ _)
      _ ≤ ∑ h ∈ Finset.range (H + 1), ((1 + K * r) / (m : ℝ)) * slotProb x EH :=
        Finset.sum_le_sum hGh
      _ = ((H + 1 : ℕ) : ℝ) * (((1 + K * r) / (m : ℝ)) * slotProb x EH) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = (((H : ℝ) + 1) * (1 + K * r) / (m : ℝ)) * slotProb x EH := by
        push_cast
        ring
      _ ≤ M * slotProb x EH :=
        mul_le_mul_of_nonneg_right hfactor hslot_nonneg
      _ ≤ M * η' := mul_le_mul_of_nonneg_left hslot_le hMpos.le
      _ = η / 3 := by
        dsimp [η']
        field_simp [hMpos.ne']
  have hErec_real : μ.real Erec ≤ η := by
    calc
      μ.real Erec ≤ μ.real Elen + μ.real Eexc + μ.real Egood := hrealErec
      _ ≤ η / 3 + η / 3 + η / 3 := by linarith
      _ = η := by ring
  have hfin : μ Erec ≠ ⊤ := measure_ne_top _ _
  rw [ENNReal.le_ofReal_iff_toReal_le hfin hη.le]
  simpa [Measure.real, μ] using hErec_real

end LevyMaps
