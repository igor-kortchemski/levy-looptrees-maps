module

public import LevyMaps.Proofs.Theorem21.SlotEstimate
public import LevyMaps.Proofs.Theorem21.ParityError
public import LevyMaps.Proofs.Theorem12.RotatedCutoff

/-!
# The looptree distance of a word and its cutoff, with parity
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW BGW.Skorokhod BGW.MetricMeasure
  BGW.RandomMaps
open scoped unitInterval NNReal ENNReal Classical

variable {N : ℕ → ℕ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)] {r : ℕ → ℝ}

private def floorFin (n : ℕ) (hn : 0 < n) (x : I) : Fin n :=
  ⟨⌊(n : ℝ) * (x : ℝ)⌋₊ % n, Nat.mod_lt _ hn⟩

private lemma floorFin_val_of_lt_one {n : ℕ} (hn : 0 < n) {x : I} (hx : (x : ℝ) < 1) :
    (floorFin n hn x : ℕ) = ⌊(n : ℝ) * (x : ℝ)⌋₊ := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : ⌊(n : ℝ) * (x : ℝ)⌋₊ < n := by
    rw [Nat.floor_lt (mul_nonneg hnpos.le x.2.1)]
    nlinarith [x.2.2]
  simp [floorFin, Nat.mod_eq_of_lt hlt]

private def finLo (n : ℕ) (hn : 0 < n) (a : Fin n) : I :=
  ⟨(a : ℝ) / n, by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hale : (a : ℝ) ≤ n := by exact_mod_cast a.isLt.le
    exact unitInterval.div_mem (by positivity) hnpos.le hale⟩

private def finHi (n : ℕ) (hn : 0 < n) (a : Fin n) : I :=
  ⟨((a : ℝ) + 1) / n, by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hle : a.val + 1 ≤ n := Nat.succ_le_of_lt a.isLt
    have hxy : ((a : ℝ) + 1) ≤ n := by exact_mod_cast hle
    exact unitInterval.div_mem (by positivity) hnpos.le hxy⟩

private lemma lt_one_and_floorFin_eq_iff {n : ℕ} (hn : 0 < n) (a : Fin n) (z : I) :
    ((z : ℝ) < 1 ∧ floorFin n hn z = a) ↔
      z ∈ Set.Ico (finLo n hn a) (finHi n hn a) := by
  constructor
  · rintro ⟨hzlt, hza⟩
    have hval : (floorFin n hn z : ℕ) = a.val := by rw [hza]
    rw [floorFin_val_of_lt_one hn hzlt] at hval
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hfloor := (Nat.floor_eq_iff (mul_nonneg hnpos.le z.2.1)).mp hval
    constructor
    · change ((a : ℝ) / n) ≤ (z : ℝ)
      rw [div_le_iff₀ hnpos]
      nlinarith [hfloor.1]
    · change (z : ℝ) < ((a : ℝ) + 1) / n
      rw [lt_div_iff₀ hnpos]
      nlinarith [hfloor.2]
  · intro hz
    have hz1 : (z : ℝ) < 1 := by
      have hle : (finHi n hn a : I) ≤ 1 := (finHi n hn a).2.2
      exact lt_of_lt_of_le (hz.2) hle
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hlo0 : ((finLo n hn a : I) : ℝ) ≤ (z : ℝ) := hz.1
    have hhi0 : (z : ℝ) < ((finHi n hn a : I) : ℝ) := hz.2
    have hlo : ((a : ℝ) / n) ≤ (z : ℝ) := by
      simpa [finLo] using hlo0
    have hhi : (z : ℝ) < ((a : ℝ) + 1) / n := by
      simpa [finHi] using hhi0
    have hge : (a.val : ℝ) ≤ (n : ℝ) * (z : ℝ) := by
      rw [div_le_iff₀ hnpos] at hlo
      nlinarith [hlo]
    have hlt : (n : ℝ) * (z : ℝ) < (a.val : ℝ) + 1 := by
      rw [lt_div_iff₀ hnpos] at hhi
      nlinarith [hhi]
    have hfloor : ⌊(n : ℝ) * (z : ℝ)⌋₊ = a.val :=
      (Nat.floor_eq_iff (mul_nonneg hnpos.le z.2.1)).mpr ⟨hge, hlt⟩
    refine ⟨hz1, ?_⟩
    apply Fin.ext
    rw [floorFin_val_of_lt_one hn hz1, hfloor]


private lemma measurable_floorFin {n : ℕ} (hn : 0 < n) :
    Measurable (floorFin n hn) := by
  have hg : Measurable (fun x : I => ⌊(n : ℝ) * (x : ℝ)⌋₊) := by
    apply Measurable.nat_floor
    exact measurable_const.mul measurable_subtype_coe
  have hmod : Measurable (fun k : ℕ => (⟨k % n, Nat.mod_lt _ hn⟩ : Fin n)) :=
    measurable_of_countable _
  have hcomp : Measurable (fun x : I =>
      (⟨⌊(n : ℝ) * (x : ℝ)⌋₊ % n, Nat.mod_lt _ hn⟩ : Fin n)) := hmod.comp hg
  convert hcomp using 1
  funext x
  rfl

private lemma volume_floorFin_apply {n : ℕ} (hn : 0 < n) (B : Set (Fin n × Fin n)) :
    (volume : Measure (I × I))
      {z : I × I | (z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1 ∧
        (floorFin n hn z.1, floorFin n hn z.2) ∈ B} =
      uniformOn (univ : Set (Fin n × Fin n)) B := by
  classical
  let Bf : Finset (Fin n × Fin n) := Finset.univ.filter (fun q => q ∈ B)
  have hB : B = (Bf : Set (Fin n × Fin n)) := by
    ext q; simp [Bf]
  let cell : Fin n × Fin n → Set (I × I) := fun q =>
    Set.Ico (finLo n hn q.1) (finHi n hn q.1) ×ˢ
      Set.Ico (finLo n hn q.2) (finHi n hn q.2)
  have hcell : ∀ q : Fin n × Fin n,
      {z : I × I | (z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1 ∧
        floorFin n hn z.1 = q.1 ∧ floorFin n hn z.2 = q.2} = cell q := by
    intro q
    ext z
    constructor
    · rintro ⟨h1, h2, hf1, hf2⟩
      exact ⟨(lt_one_and_floorFin_eq_iff hn q.1 z.1).mp ⟨h1, hf1⟩,
        (lt_one_and_floorFin_eq_iff hn q.2 z.2).mp ⟨h2, hf2⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨h1', hf1⟩ := (lt_one_and_floorFin_eq_iff hn q.1 z.1).mpr h1
      obtain ⟨h2', hf2⟩ := (lt_one_and_floorFin_eq_iff hn q.2 z.2).mpr h2
      exact ⟨h1', h2', hf1, hf2⟩
  have hcellvol : ∀ q : Fin n × Fin n, (volume : Measure (I × I)) (cell q) =
      ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal ((n : ℝ)⁻¹) := by
    intro q
    dsimp [cell]
    rw [Measure.volume_eq_prod I I, Measure.prod_prod, unitInterval.volume_Ico, unitInterval.volume_Ico]
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hdiff : ∀ a : Fin n,
        ((finHi n hn a : I) : ℝ) - ((finLo n hn a : I) : ℝ) = (n : ℝ)⁻¹ := by
      intro a
      simp only [finHi, finLo]
      field_simp [hnpos.ne']
      ring
    rw [hdiff q.1, hdiff q.2]
  have hS : {z : I × I | (z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1 ∧
      (floorFin n hn z.1, floorFin n hn z.2) ∈ B}
      = ⋃ q ∈ Bf, cell q := by
    ext z
    constructor
    · rintro ⟨h1, h2, hf⟩
      refine Set.mem_iUnion₂.mpr ⟨(floorFin n hn z.1, floorFin n hn z.2), ?_, ?_⟩
      · simp only [Bf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hf
      · rw [← hcell]; exact ⟨h1, h2, rfl, rfl⟩
    · intro h
      rcases Set.mem_iUnion₂.mp h with ⟨q, hq, hzq⟩
      have hqB : q ∈ B := by
        simpa [Bf] using hq
      have hz' : z ∈ {z : I × I | (z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1 ∧
          floorFin n hn z.1 = q.1 ∧ floorFin n hn z.2 = q.2} := by
        rwa [← hcell] at hzq
      refine ⟨hz'.1, hz'.2.1, ?_⟩
      rw [hz'.2.2.1, hz'.2.2.2]
      exact hqB
  have hdisj : (↑Bf : Set (Fin n × Fin n)).PairwiseDisjoint cell := by
    intro q1 _ q2 _ hne
    change Disjoint (cell q1) (cell q2)
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have hz1' : z ∈ {z : I × I | (z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1 ∧
        floorFin n hn z.1 = q1.1 ∧ floorFin n hn z.2 = q1.2} := by
      rwa [← hcell] at hz1
    have hz2' : z ∈ {z : I × I | (z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1 ∧
        floorFin n hn z.1 = q2.1 ∧ floorFin n hn z.2 = q2.2} := by
      rwa [← hcell] at hz2
    apply hne
    exact Prod.ext (hz1'.2.2.1.symm.trans hz2'.2.2.1) (hz1'.2.2.2.symm.trans hz2'.2.2.2)
  have hcell_meas : ∀ q ∈ Bf, MeasurableSet (cell q) := by
    intro q _
    dsimp [cell]
    exact measurableSet_Ico.prod measurableSet_Ico
  have hc : ENNReal.ofReal ((n : ℝ)⁻¹) = (n : ENNReal)⁻¹ := by
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
    simpa using ENNReal.ofReal_inv_of_pos hnpos
  calc
    (volume : Measure (I × I)) {z : I × I | (z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1 ∧
        (floorFin n hn z.1, floorFin n hn z.2) ∈ B}
        = (volume : Measure (I × I)) (⋃ q ∈ Bf, cell q) := by rw [hS]
    _ = ∑ q ∈ Bf, (volume : Measure (I × I)) (cell q) :=
          measure_biUnion_finset hdisj hcell_meas
    _ = ∑ q ∈ Bf, ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal ((n : ℝ)⁻¹) := by
          apply Finset.sum_congr rfl
          intro q _; exact hcellvol q
    _ = (Bf.card : ENNReal) *
          (ENNReal.ofReal ((n : ℝ)⁻¹) * ENNReal.ofReal ((n : ℝ)⁻¹)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ = uniformOn (univ : Set (Fin n × Fin n)) B := by
          rw [hB, uniformOn_univ, Measure.count_apply_finset, hc]
          have hn0 : (n : ENNReal) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
          have hnt : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
          simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
            ENNReal.div_eq_inv_mul]
          rw [← ENNReal.mul_inv (Or.inl hn0) (Or.inl hnt)]
          exact mul_comm _ _

open scoped Classical in

private lemma card_filter_prod {α β : Type*} [Fintype α] [Fintype β]
    (B : Set (α × β)) :
    (Finset.univ.filter (fun q : α × β => q ∈ B)).card =
      ∑ a : α, (Finset.univ.filter (fun b : β => (a, b) ∈ B)).card := by
  classical
  let Bf : Finset (α × β) := Finset.univ.filter (fun q => q ∈ B)
  have h := Finset.card_eq_sum_card_fiberwise (s := Bf) (t := Finset.univ)
    (f := Prod.fst) (fun q _ => Finset.mem_univ q.1)
  rw [h]
  apply Finset.sum_congr rfl
  intro a _
  have hfilter : Bf.filter (fun q : α × β => q.1 = a) =
      (Finset.univ.filter (fun b : β => (a, b) ∈ B)).image (fun b => (a, b)) := by
    ext q
    constructor
    · intro hq
      simp only [Finset.mem_filter, Bf, Finset.mem_univ, true_and] at hq
      refine Finset.mem_image.mpr ⟨q.2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hqeq : q = (a, q.2) := Prod.ext hq.2 rfl
        rw [← hqeq]
        exact hq.1
      · exact Prod.ext hq.2.symm rfl
    · intro hq
      rcases Finset.mem_image.mp hq with ⟨b, hb, rfl⟩
      have hb' : (a, b) ∈ B := by simpa using hb
      simp only [Finset.mem_filter, Bf, Finset.mem_univ, true_and]
      exact ⟨hb', trivial⟩
  rw [hfilter, Finset.card_image_of_injective]
  intro b1 b2 h
  exact congrArg Prod.snd h

open scoped Classical in
private lemma lintegral_uniformOn_apply {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (hα : Nonempty α) (hβ : Nonempty β) (B : Set (α × β)) :
    ∫⁻ a, uniformOn (univ : Set β) {b | (a, b) ∈ B} ∂(uniformOn (univ : Set α)) =
      uniformOn (univ : Set (α × β)) B := by
  classical
  let Bf : Finset (α × β) := Finset.univ.filter (fun q => q ∈ B)
  let Fa : α → Finset β := fun a => Finset.univ.filter (fun b => (a, b) ∈ B)
  have hB : B = (Bf : Set (α × β)) := by ext q; simp [Bf]
  have hFa : ∀ a, {b : β | (a, b) ∈ B} = (Fa a : Set β) := by
    intro a; ext b; simp [Fa]
  have hαpos : 0 < Fintype.card α := Fintype.card_pos_iff.mpr hα
  have hβpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr hβ
  rw [lintegral_fintype]
  have hsing : ∀ a : α, (uniformOn (univ : Set α) : Measure α) {a} =
      (Fintype.card α : ENNReal)⁻¹ := by
    intro a
    have h1 : Measure.count ({a} : Set α) = 1 := by simp
    rw [uniformOn_univ, h1, ENNReal.div_eq_inv_mul, mul_one]
  simp_rw [hsing]
  have hterm : ∀ a : α, uniformOn (univ : Set β) {b : β | (a, b) ∈ B} =
      ((Fa a).card : ENNReal) * (Fintype.card β : ENNReal)⁻¹ := by
    intro a
    rw [hFa a, uniformOn_univ, Measure.count_apply_finset, ENNReal.div_eq_inv_mul, mul_comm]
  simp_rw [hterm]
  have hsum : (∑ a : α, ((Fa a).card : ENNReal)) = (Bf.card : ENNReal) := by
    rw [← Nat.cast_sum, card_filter_prod B]
  calc
    ∑ a, ((Fa a).card : ENNReal) * (Fintype.card β : ENNReal)⁻¹ *
            (Fintype.card α : ENNReal)⁻¹
        = (∑ a, ((Fa a).card : ENNReal)) *
            ((Fintype.card β : ENNReal)⁻¹ * (Fintype.card α : ENNReal)⁻¹) := by
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro a _
            ring
    _ = (Bf.card : ENNReal) *
            ((Fintype.card β : ENNReal)⁻¹ * (Fintype.card α : ENNReal)⁻¹) := by rw [hsum]
    _ = uniformOn (univ : Set (α × β)) B := by
            rw [hB, uniformOn_univ, Measure.count_apply_finset, Fintype.card_prod, Nat.cast_mul,
              ENNReal.div_eq_inv_mul]
            have hcα : (Fintype.card α : ENNReal) ≠ 0 := by
              exact_mod_cast (Nat.ne_of_gt hαpos)
            have hcβ : (Fintype.card β : ENNReal) ≠ 0 := by
              exact_mod_cast (Nat.ne_of_gt hβpos)
            have htα : (Fintype.card α : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
            have htβ : (Fintype.card β : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
            rw [ENNReal.mul_inv (Or.inl hcα) (Or.inl htα)]
            ring

open scoped Classical in

private lemma prod_volume_floor_apply {n : ℕ} (hn : 0 < n) (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν]
    (A : Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × Fin n × Fin n)) :
    (arrangedLaw ν).prod (volume : Measure (I × I))
      {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1 ∧
        (w.1, floorFin n hn w.2.1, floorFin n hn w.2.2) ∈ A} =
    ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
      {q | ((x, q.1), q.2.1, q.2.2) ∈ A} ∂ν := by
  classical
  let S : Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) :=
    {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1 ∧
      (w.1, floorFin n hn w.2.1, floorFin n hn w.2.2) ∈ A}
  have hfmeas : Measurable (floorFin n hn) := measurable_floorFin hn
  have hΦmeas : Measurable (fun w : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) =>
      (w.1, floorFin n hn w.2.1, floorFin n hn w.2.2)) := by
    apply Measurable.prodMk
    · exact measurable_fst
    · apply Measurable.prodMk
      · exact hfmeas.comp (measurable_fst.comp measurable_snd)
      · exact hfmeas.comp (measurable_snd.comp measurable_snd)
  have hAmeas : MeasurableSet A := (Set.to_countable A).measurableSet
  have hTmeas : MeasurableSet {w : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) |
      (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1} := by
    apply MeasurableSet.inter
    · exact (measurable_subtype_coe.comp (measurable_fst.comp measurable_snd))
        measurableSet_Iio
    · exact (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))
        measurableSet_Iio
  have hSmeas : MeasurableSet S := by
    dsimp [S]
    convert hTmeas.inter (hΦmeas hAmeas) using 1
    ext w
    simp [and_assoc]
  let f : ((Fin n → ℕ) × Equiv.Perm (Fin n)) → ENNReal :=
    fun ω => (volume : Measure (I × I)) (Prod.mk ω ⁻¹' S)
  have hfcount : Measurable f := measurable_of_countable f
  have hstep1 : (arrangedLaw ν).prod (volume : Measure (I × I)) S =
      ∫⁻ ω, f ω ∂(arrangedLaw ν) := by
    dsimp [f]
    exact Measure.prod_apply hSmeas
  have hstep2 : ∫⁻ ω, f ω ∂(arrangedLaw ν) =
      ∫⁻ x, ∫⁻ p, f (x, p) ∂(uniformOn (univ : Set (Equiv.Perm (Fin n)))) ∂ν := by
    rw [arrangedLaw]
    exact lintegral_prod f hfcount.aemeasurable
  have hinner : ∀ x p, f (x, p) =
      uniformOn (univ : Set (Fin n × Fin n))
        {q : Fin n × Fin n | ((x, p), q) ∈ A} := by
    intro x p
    have h := volume_floorFin_apply (n := n) hn
      (B := {q : Fin n × Fin n | ((x, p), q) ∈ A})
    simpa [f, S] using h
  have hstep3 : (∫⁻ x, ∫⁻ p, f (x, p)
      ∂(uniformOn (univ : Set (Equiv.Perm (Fin n)))) ∂ν) =
      ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
        {q | ((x, q.1), q.2.1, q.2.2) ∈ A} ∂ν := by
    apply lintegral_congr
    intro x
    let B : Set (Equiv.Perm (Fin n) × Fin n × Fin n) :=
      {q | ((x, q.1), q.2.1, q.2.2) ∈ A}
    have h := lintegral_uniformOn_apply
      (α := Equiv.Perm (Fin n)) (β := Fin n × Fin n)
      ⟨Equiv.refl (Fin n)⟩ ⟨(⟨0, hn⟩, ⟨0, hn⟩)⟩ B
    calc
      ∫⁻ p, f (x, p) ∂(uniformOn (univ : Set (Equiv.Perm (Fin n))))
          = ∫⁻ p, uniformOn (univ : Set (Fin n × Fin n))
              {q : Fin n × Fin n | ((x, p), q) ∈ A}
              ∂(uniformOn (univ : Set (Equiv.Perm (Fin n)))) := by
                apply lintegral_congr
                intro p
                exact hinner x p
      _ = ∫⁻ p, uniformOn (univ : Set (Fin n × Fin n))
              {b : Fin n × Fin n | (p, b) ∈ B}
              ∂(uniformOn (univ : Set (Equiv.Perm (Fin n)))) := by
                apply lintegral_congr
                intro p
                congr 1
      _ = uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n)) B := h
  calc
    (arrangedLaw ν).prod (volume : Measure (I × I))
        {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1 ∧
          (w.1, floorFin n hn w.2.1, floorFin n hn w.2.2) ∈ A}
        = (arrangedLaw ν).prod (volume : Measure (I × I)) S := rfl
    _ = ∫⁻ ω, f ω ∂(arrangedLaw ν) := hstep1
    _ = ∫⁻ x, ∫⁻ p, f (x, p)
          ∂(uniformOn (univ : Set (Equiv.Perm (Fin n)))) ∂ν := hstep2
    _ = ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
          {q | ((x, q.1), q.2.1, q.2.2) ∈ A} ∂ν := hstep3


private lemma arrangedLaw_preimage_fst {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν] (S : Set (Fin n → ℕ)) :
    arrangedLaw ν {ω | ω.1 ∈ S} = ν S := by
  have h : {ω : (Fin n → ℕ) × Equiv.Perm (Fin n) | ω.1 ∈ S} =
      S ×ˢ (univ : Set (Equiv.Perm (Fin n))) := by
    ext ω; simp
  rw [h, arrangedLaw, Measure.prod_prod]
  have hu : (uniformOn (univ : Set (Equiv.Perm (Fin n)))) univ = 1 :=
    uniformOn_of_univ Set.finite_univ ⟨Equiv.refl (Fin n), Set.mem_univ _⟩
  rw [hu, mul_one]


private lemma volume_I_prod_univ : (volume : Measure (I × I)) univ = 1 := by
  have hU : (univ : Set (I × I)) = (univ : Set I) ×ˢ (univ : Set I) := by
    ext z; simp
  rw [hU, Measure.volume_eq_prod I I, Measure.prod_prod]
  simp [measure_univ]


private lemma prod_volume_preimage_fst_apply {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν] (S : Set (Fin n → ℕ)) :
    ((arrangedLaw ν).prod (volume : Measure (I × I))) {w | w.1.1 ∈ S} = ν S := by
  have h : {w : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) | w.1.1 ∈ S} =
      {ω : (Fin n → ℕ) × Equiv.Perm (Fin n) | ω.1 ∈ S} ×ˢ (univ : Set (I × I)) := by
    ext w; simp
  rw [h, Measure.prod_prod, arrangedLaw_preimage_fst, volume_I_prod_univ, mul_one]

open scoped Classical in

private lemma wordCode_zero (n : ℕ) (r : ℝ) (k : ℕ → ℕ) (z : I × I) :
    wordCode n r k 0 z = wordLoopDist k
      ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊ ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊ / r := by
  simp [wordCode]

private lemma floor_mul_min (n : ℕ) (x y : I) :
    ⌊(n : ℝ) * (min x y : I)⌋₊ =
      min ⌊(n : ℝ) * (x : ℝ)⌋₊ ⌊(n : ℝ) * (y : ℝ)⌋₊ := by
  have hmin : ((min x y : I) : ℝ) = min (x : ℝ) (y : ℝ) := Icc.coe_inf
  rw [hmin]
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · rw [min_eq_left hxy, min_eq_left]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg n))
  · rw [min_eq_right hyx, min_eq_right]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hyx (Nat.cast_nonneg n))

private lemma floor_mul_max (n : ℕ) (x y : I) :
    ⌊(n : ℝ) * (max x y : I)⌋₊ =
      max ⌊(n : ℝ) * (x : ℝ)⌋₊ ⌊(n : ℝ) * (y : ℝ)⌋₊ := by
  have hmax : ((max x y : I) : ℝ) = max (x : ℝ) (y : ℝ) := Icc.coe_sup
  rw [hmax]
  rcases le_total (x : ℝ) (y : ℝ) with hxy | hyx
  · rw [max_eq_right hxy, max_eq_right]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg n))
  · rw [max_eq_left hyx, max_eq_left]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hyx (Nat.cast_nonneg n))

private lemma floor_mul_le_n (n : ℕ) (x : I) :
    ⌊(n : ℝ) * (x : ℝ)⌋₊ ≤ n := by
  have hx : (n : ℝ) * (x : ℝ) ≤ (n : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left x.2.2 (Nat.cast_nonneg n)
  have h := Nat.floor_mono hx
  simpa using h

private lemma floor_mul_min_fin {n : ℕ} (hn : 0 < n) {z : I × I}
    (hz : (z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1) :
    ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊ =
      ((min (floorFin n hn z.1) (floorFin n hn z.2) : Fin n) : ℕ) := by
  rw [floor_mul_min, Fin.val_min, floorFin_val_of_lt_one hn hz.1,
    floorFin_val_of_lt_one hn hz.2]

private lemma floor_mul_max_fin {n : ℕ} (hn : 0 < n) {z : I × I}
    (hz : (z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1) :
    ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊ =
      ((max (floorFin n hn z.1) (floorFin n hn z.2) : Fin n) : ℕ) := by
  rw [floor_mul_max, Fin.val_max, floorFin_val_of_lt_one hn hz.1,
    floorFin_val_of_lt_one hn hz.2]


private lemma prod_volume_z_apply {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν] (S : Set (I × I)) :
    ((arrangedLaw ν).prod (volume : Measure (I × I))) {w | w.2 ∈ S} =
      (volume : Measure (I × I)) S := by
  have h : {w : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) | w.2 ∈ S} =
      (univ : Set ((Fin n → ℕ) × Equiv.Perm (Fin n))) ×ˢ S := by
    ext w; simp
  rw [h, Measure.prod_prod]
  have h1 : arrangedLaw ν univ = 1 := by
    rw [arrangedLaw]
    have hU : (univ : Set ((Fin n → ℕ) × Equiv.Perm (Fin n))) =
        (univ : Set (Fin n → ℕ)) ×ˢ (univ : Set (Equiv.Perm (Fin n))) := by
      ext w; simp
    rw [hU, Measure.prod_prod]
    have hu : (uniformOn (univ : Set (Equiv.Perm (Fin n)))) univ = 1 :=
      uniformOn_of_univ Set.finite_univ ⟨Equiv.refl (Fin n), Set.mem_univ _⟩
    rw [hu, mul_one]
    exact measure_univ
  rw [h1, one_mul]

private lemma prod_volume_boundary_zero {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν] :
    ((arrangedLaw ν).prod (volume : Measure (I × I)))
      {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)} = 0 := by
  have hzeroI : (volume : Measure I) {x : I | (x : ℝ) = 1} = 0 := by
    have hs : {x : I | (x : ℝ) = 1} = {1} := by ext x; simp
    rw [hs]; simp
  have hvol1 : (volume : Measure (I × I)) {z : I × I | (z.1 : ℝ) = 1} = 0 := by
    have hset : {z : I × I | (z.1 : ℝ) = 1} =
        {x : I | (x : ℝ) = 1} ×ˢ (univ : Set I) := by ext z; simp
    rw [hset, Measure.volume_eq_prod I I, Measure.prod_prod, hzeroI, zero_mul]
  have hvol2 : (volume : Measure (I × I)) {z : I × I | (z.2 : ℝ) = 1} = 0 := by
    have hset : {z : I × I | (z.2 : ℝ) = 1} =
        (univ : Set I) ×ˢ {y : I | (y : ℝ) = 1} := by ext z; simp
    rw [hset, Measure.volume_eq_prod I I, Measure.prod_prod, hzeroI, mul_zero]
  have hSzero : (volume : Measure (I × I))
      {z : I × I | ¬ ((z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1)} = 0 := by
    have hsub : {z : I × I | ¬ ((z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1)} ⊆
        {z : I × I | (z.1 : ℝ) = 1} ∪ {z : I × I | (z.2 : ℝ) = 1} := by
      intro z hz
      by_cases h1 : (z.1 : ℝ) < 1
      · right
        have hnot2 : ¬ ((z.2 : ℝ) < 1) := fun h2 => hz ⟨h1, h2⟩
        have hle2 : (1 : ℝ) ≤ (z.2 : ℝ) := le_of_not_gt hnot2
        have hle2' : (z.2 : ℝ) ≤ 1 := z.2.2.2
        change (z.2 : ℝ) = 1
        linarith
      · left
        have hle1 : (1 : ℝ) ≤ (z.1 : ℝ) := le_of_not_gt h1
        have hle1' : (z.1 : ℝ) ≤ 1 := z.1.2.2
        change (z.1 : ℝ) = 1
        linarith
    refine le_antisymm ?_ zero_le
    calc
      (volume : Measure (I × I)) {z : I × I | ¬ ((z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1)}
          ≤ (volume : Measure (I × I))
              ({z : I × I | (z.1 : ℝ) = 1} ∪ {z : I × I | (z.2 : ℝ) = 1}) :=
            measure_mono hsub
      _ ≤ (volume : Measure (I × I)) {z : I × I | (z.1 : ℝ) = 1} +
            (volume : Measure (I × I)) {z : I × I | (z.2 : ℝ) = 1} := measure_union_le _ _
      _ = 0 := by rw [hvol1, hvol2, add_zero]
  have h1 := prod_volume_z_apply ν {z : I × I | ¬ ((z.1 : ℝ) < 1 ∧ (z.2 : ℝ) < 1)}
  rw [hSzero] at h1
  simpa using h1


private lemma pathHeight_wordPath_eq (n : ℕ) {r : ℝ} (hr : 0 < r) (k : ℕ → ℕ)
    {s t : I} (hst : s ≤ t) :
    pathHeight (wordPath n r k) s t =
      (∑ i ∈ Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊,
        residualGap k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ i) / r := by
  set S : ℕ := ⌊(n : ℝ) * (s : ℝ)⌋₊
  set T : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  have h0s : (0 : I) ≤ s := s.2.1
  have hinf0 : pathInf (wordPath n r k) 0 s = (wordInf k 0 S : ℝ) / r := by
    simpa [S] using pathInf_wordPath n hr k h0s
  have hinfst : pathInf (wordPath n r k) s t = (wordInf k S T : ℝ) / r := by
    simpa [S, T] using pathInf_wordPath n hr k hst
  have hmax : max (pathInf (wordPath n r k) 0 s) (pathInf (wordPath n r k) s t) =
      (max (wordInf k 0 S) (wordInf k S T) : ℝ) / r := by
    rw [hinf0, hinfst, ← max_div_div_right hr.le]
  have hfs : wordPath n r k s = (wordWalk k S : ℝ) / r := rfl
  have hft : wordPath n r k t = (wordWalk k T : ℝ) / r := rfl
  have hST : S ≤ T := by
    dsimp [S, T]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
  have hsum := sum_abs_wordResidual_sub k hST
  have hsumR : ((∑ i ∈ Finset.range T,
      |(wordResidual k i S : ℤ) - (wordResidual k i T : ℤ)| : ℤ) : ℝ) =
      ((wordWalk k S - max (wordInf k 0 S) (wordInf k S T) +
        (wordWalk k T - wordInf k S T) : ℤ) : ℝ) := by
    exact_mod_cast hsum
  have hgap_sum : (∑ i ∈ Finset.range T, residualGap k S T i) =
      ((∑ i ∈ Finset.range T,
        |(wordResidual k i S : ℤ) - (wordResidual k i T : ℤ)| : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [residualGap, Int.cast_abs]
  have hrhs : (∑ i ∈ Finset.range T, residualGap k S T i) / r =
      (wordPath n r k s - max (pathInf (wordPath n r k) 0 s)
        (pathInf (wordPath n r k) s t) +
        (wordPath n r k t - pathInf (wordPath n r k) s t)) := by
    rw [hgap_sum, hsumR, hmax, hfs, hft, hinfst]
    push_cast
    field_simp [hr.ne']
  simpa [pathHeight, S, T] using hrhs.symm

private lemma eps_lt_step_iff_floor_lt {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (k : ℕ) :
    ε < ((k : ℝ) - 1) / r ↔ ⌊ε * r + 1⌋₊ < k := by
  have hnonneg : (0 : ℝ) ≤ ε * r + 1 := by positivity
  rw [Nat.floor_lt hnonneg]
  rw [lt_div_iff₀ hr]
  constructor <;> intro h <;> linarith

private lemma abs_distanceLarge_le (k : ℕ) (h : ℝ) :
    |min h ((k : ℝ) - h) - min h ((k : ℝ) - 1 - h)| ≤ 1 := by
  have hb := abs_min_sub_min_le_max h ((k : ℝ) - h) h ((k : ℝ) - 1 - h)
  have hdiff : ((k : ℝ) - h) - ((k : ℝ) - 1 - h) = 1 := by ring
  rw [hdiff, sub_self, abs_zero] at hb
  simpa using hb


/-- The distance code of a word and the code of its path with a cutoff differ by the parity error of the
small degrees and a constant for each large degree. -/
private lemma abs_wordLoopDist_sub_parityCutoffCode_le (n : ℕ) {r : ℝ} (hr : 0 < r)
    (a : ℝ) (k : ℕ → ℕ) {s t : I} (hst : s ≤ t) {ε : ℝ} (hε : 0 < ε)
    (hT : ⌊(n : ℝ) * (t : ℝ)⌋₊ ≤ n) :
    |wordLoopDist k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊ / r -
        cutoffCode distCost ((a + 1) / 2) ε (wordPath n r k) s t| ≤
      (|smallParityError a ⌊ε * r + 1⌋₊ k ⌊(n : ℝ) * (s : ℝ)⌋₊ ⌊(n : ℝ) * (t : ℝ)⌋₊| +
        (((Finset.range ⌊(n : ℝ) * (t : ℝ)⌋₊).filter fun i =>
          ⌊ε * r + 1⌋₊ < k i).card : ℝ)) / r := by
  classical
  set S : ℕ := ⌊(n : ℝ) * (s : ℝ)⌋₊
  set T : ℕ := ⌊(n : ℝ) * (t : ℝ)⌋₊
  set B : ℕ := ⌊ε * r + 1⌋₊
  have hST : S ≤ T := by
    dsimp [S, T]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n))
  have hB1 : 1 ≤ B := by
    dsimp [B]
    rw [Nat.one_le_floor_iff]
    have : 0 < ε * r := mul_pos hε hr
    linarith
  let hfun : ℕ → ℝ := fun i => residualGap k S T i
  let wfun : ℕ → ℝ := fun i => min (hfun i) ((k i : ℝ) - hfun i)
  let vfun : ℕ → ℝ := fun i => distCost (hfun i / r) (((k i : ℝ) - 1) / r)
  have hres_div : ∀ i, |(wordResidual k i S : ℝ) / r - (wordResidual k i T : ℝ) / r| =
      hfun i / r := by
    intro i
    rw [← sub_div, abs_div, abs_of_pos hr]
    rfl
  have hpath := pathHeight_wordPath_eq n hr k hst
  have htsum := tsum_largeJumps_wordPath n hr k hε
    (fun q : ℝ × ℝ × ℝ => distCost |q.1 - q.2.1| q.2.2 -
      ((a + 1) / 2) * |q.1 - q.2.1|) s t
  have hcut : cutoffCode distCost ((a + 1) / 2) ε (wordPath n r k) s t =
      (∑ i ∈ Finset.range n,
        if B < k i then vfun i - ((a + 1) / 2) * (hfun i / r) else 0) +
        ((a + 1) / 2) * ((∑ i ∈ Finset.range T, hfun i) / r) := by
    rw [cutoffCode, htsum, hpath]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have hcond : ε < ((k i : ℝ) - 1) / r ↔ B < k i :=
        eps_lt_step_iff_floor_lt hr hε (k i)
      by_cases hc : B < k i
      · have hc' : ε < ((k i : ℝ) - 1) / r := hcond.mpr hc
        simp only [hc', ↓reduceIte, hc]
        rw [hres_div i]
      · have hc' : ¬ ε < ((k i : ℝ) - 1) / r := fun h => hc (hcond.mp h)
        simp [hc, hc']
  have hIco_zero : ∀ i ∈ Finset.Ico T n,
      (if B < k i then vfun i - ((a + 1) / 2) * (hfun i / r) else 0) = 0 := by
    intro i hi
    have hTi : T ≤ i := (Finset.mem_Ico.mp hi).1
    have hSi : S ≤ i := le_trans hST hTi
    have hgap : hfun i = 0 := by
      dsimp [hfun, residualGap]
      have hS0 : wordResidual k i S = 0 := by
        unfold wordResidual
        rw [ite_eq_right (not_lt.mpr hSi)]
      have hT0 : wordResidual k i T = 0 := by
        unfold wordResidual
        rw [ite_eq_right (not_lt.mpr hTi)]
      simp [hS0, hT0]
    have hcutzero : (if B < k i then vfun i - ((a + 1) / 2) * (hfun i / r) else 0) = 0 := by
      by_cases hc : B < k i
      · have hk2 : 2 ≤ k i := by omega
        have hk1 : (1 : ℝ) < (k i : ℝ) := by exact_mod_cast (show 1 < k i by omega)
        have hnonneg : 0 ≤ ((k i : ℝ) - 1) / r := div_nonneg (by linarith) hr.le
        simp [hc, vfun, distCost, hgap, hnonneg]
      · simp [hc]
    exact hcutzero
  have hsum_n : (∑ i ∈ Finset.range n,
        if B < k i then vfun i - ((a + 1) / 2) * (hfun i / r) else 0) =
      ∑ i ∈ Finset.range T,
        if B < k i then vfun i - ((a + 1) / 2) * (hfun i / r) else 0 := by
    rw [← Finset.sum_range_add_sum_Ico
      (fun i => if B < k i then vfun i - ((a + 1) / 2) * (hfun i / r) else 0) hT]
    have hzero : (∑ i ∈ Finset.Ico T n,
        if B < k i then vfun i - ((a + 1) / 2) * (hfun i / r) else 0) = 0 :=
      Finset.sum_eq_zero hIco_zero
    rw [hzero, add_zero]
  have hph : ((a + 1) / 2) * ((∑ i ∈ Finset.range T, hfun i) / r) =
      ∑ i ∈ Finset.range T, ((a + 1) / 2) * hfun i / r := by
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc]
  let cfun : ℕ → ℝ := fun i => if B < k i then vfun i else ((a + 1) / 2) * hfun i / r
  have hcut' : cutoffCode distCost ((a + 1) / 2) ε (wordPath n r k) s t =
      ∑ i ∈ Finset.range T, cfun i := by
    rw [hcut, hsum_n, hph, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hc : B < k i
    · simp [cfun, hc]
      ring
    · simp [cfun, hc]
  have hword : wordLoopDist k S T / r = (∑ i ∈ Finset.range T, wfun i) / r := by
    unfold wordLoopDist
    rfl
  let large : Finset ℕ := (Finset.range T).filter fun i => B < k i
  let small : Finset ℕ := (Finset.range T).filter fun i => k i ≤ B
  have hsmall_not : small = (Finset.range T).filter fun i => ¬ B < k i := by
    ext i
    simp [small]
  have hdiff : wordLoopDist k S T / r -
        cutoffCode distCost ((a + 1) / 2) ε (wordPath n r k) s t =
      (∑ i ∈ large, (wfun i - r * vfun i) +
        ∑ i ∈ small, (wfun i - ((a + 1) / 2) * hfun i)) / r := by
    have hsum_c : (∑ i ∈ Finset.range T, wfun i) / r -
        (∑ i ∈ Finset.range T, cfun i) =
        (∑ i ∈ Finset.range T, (wfun i - r * cfun i)) / r := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div]
      congr 1
      field_simp [hr.ne']
    have hsplit : (∑ i ∈ Finset.range T, (wfun i - r * cfun i)) =
        ∑ i ∈ large, (wfun i - r * vfun i) +
          ∑ i ∈ small, (wfun i - ((a + 1) / 2) * hfun i) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range T)
        (fun i => B < k i) (fun i => wfun i - r * cfun i)]
      congr 1
      · apply Finset.sum_congr rfl
        intro i hi
        have hbi : B < k i := (Finset.mem_filter.mp hi).2
        simp [cfun, hbi]
      · rw [hsmall_not]
        apply Finset.sum_congr rfl
        intro i hi
        have hbi : ¬ B < k i := (Finset.mem_filter.mp hi).2
        have hki : k i ≤ B := le_of_not_gt hbi
        simp [cfun, hbi]
        field_simp [hr.ne']
    rw [hword, hcut', hsum_c, hsplit]
  have hlarge_bound : |∑ i ∈ large, (wfun i - r * vfun i)| ≤
      (large.card : ℝ) := by
    have hterm : ∀ i ∈ large, |wfun i - r * vfun i| ≤ 1 := by
      intro i hi
      have hbi : B < k i := (Finset.mem_filter.mp hi).2
      have hki : 2 ≤ k i := by omega
      have hvar : r * vfun i = min (hfun i) ((k i : ℝ) - 1 - hfun i) := by
        dsimp [vfun, distCost]
        have h1 : ((k i : ℝ) - 1) / r - hfun i / r =
            (((k i : ℝ) - 1) - hfun i) / r := by ring
        rw [h1, min_div_div_right hr.le, mul_div_cancel₀ _ hr.ne']
      rw [hvar]
      dsimp [wfun]
      have := abs_distanceLarge_le (k i) (hfun i)
      simpa [sub_sub] using this
    calc
      |∑ i ∈ large, (wfun i - r * vfun i)|
          ≤ ∑ i ∈ large, |wfun i - r * vfun i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ large, (1 : ℝ) := Finset.sum_le_sum hterm
      _ = (large.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring
  have hsmall_eq : (∑ i ∈ small, (wfun i - ((a + 1) / 2) * hfun i)) =
      smallParityError a B k S T := by
    unfold smallParityError
    have hfilt : (∑ i ∈ small, (wfun i - ((a + 1) / 2) * hfun i)) =
        ∑ i ∈ Finset.range T,
          if k i ≤ B then (wfun i - ((a + 1) / 2) * hfun i) else 0 := by
      dsimp [small]
      rw [Finset.sum_filter]
    rw [hfilt]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hki : k i ≤ B
    · simp only [hki, ↓reduceIte]
      dsimp [wfun, hfun, distanceTerm, residualGap]
      ring
    · simp [hki]
  rw [hdiff]
  simp only [abs_div, abs_of_pos hr]
  have hnum : |(∑ i ∈ large, (wfun i - r * vfun i)) +
        (∑ i ∈ small, (wfun i - ((a + 1) / 2) * hfun i))| ≤
      |smallParityError a B k S T| + (large.card : ℝ) := by
    have h1 : |(∑ i ∈ large, (wfun i - r * vfun i)) +
          (∑ i ∈ small, (wfun i - ((a + 1) / 2) * hfun i))| ≤
        |∑ i ∈ large, (wfun i - r * vfun i)| +
          |∑ i ∈ small, (wfun i - ((a + 1) / 2) * hfun i)| := abs_add_le _ _
    have h2 : |∑ i ∈ small, (wfun i - ((a + 1) / 2) * hfun i)| =
        |smallParityError a B k S T| := by rw [hsmall_eq]
    linarith
  exact div_le_div_of_nonneg_right hnum hr.le

private lemma smallDegreeEnergy_sup_eq_sum {n : ℕ} (x : Fin n → ℕ) :
    smallDegreeEnergy (Finset.univ.sup x) x =
      ∑ i : Fin n, (x i : ℝ) * ((x i : ℝ) - 1) := by
  classical
  unfold smallDegreeEnergy
  have hfilt : Finset.univ.filter (fun i => x i ≤ Finset.univ.sup x) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact Finset.le_sup (Finset.mem_univ i)
  rw [hfilt]

private lemma sum_rescaled_sq_eq {n : ℕ} (x : Fin n → ℕ) (hx : (∑ i, x i) + 1 = n)
    {r : ℝ} (hr : r ≠ 0) :
    ∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2 =
      (smallDegreeEnergy (Finset.univ.sup x) x + 1) / r ^ 2 := by
  have hsum_cast : (∑ i : Fin n, (x i : ℝ)) = (n : ℝ) - 1 := by
    have h := congrArg (fun k : ℕ => (k : ℝ)) hx
    push_cast at h
    linarith
  have hsum_m1 : (∑ i : Fin n, ((x i : ℝ) - 1)) = -1 := by
    rw [Finset.sum_sub_distrib, hsum_cast]
    simp
  have hsq : (∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2) =
      (∑ i : Fin n, ((x i : ℝ) - 1) ^ 2) / r ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    field_simp [hr]
  have hident : (∑ i : Fin n, ((x i : ℝ) - 1) ^ 2) =
      (∑ i : Fin n, (x i : ℝ) * ((x i : ℝ) - 1)) + 1 := by
    have : (∑ i : Fin n, ((x i : ℝ) - 1) ^ 2) =
        ∑ i : Fin n, ((x i : ℝ) * ((x i : ℝ) - 1) - ((x i : ℝ) - 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [this, Finset.sum_sub_distrib, hsum_m1]
    ring
  rw [hsq, hident, smallDegreeEnergy_sup_eq_sum]


/-- On a localized row the number of letters above the cutoff is a small part of `r`. -/
private lemma card_large_le_of_energy {n : ℕ} {r ε l C : ℝ} (hr : 0 < r) (hr1 : 1 ≤ r)
    (hε : 0 < ε) (hl : 0 < l) {x : Fin n → ℕ} {p : Equiv.Perm (Fin n)} {T : ℕ} (hT : T ≤ n)
    (hsum : (∑ i, x i) + 1 = n)
    (hEle : smallDegreeEnergy (Finset.univ.sup x) x ≤ C * r ^ 2)
    (hrlarge : 2 * (C + 1) / (l * ε ^ 2) ≤ r) :
    (((Finset.range T).filter fun i => ⌊ε * r + 1⌋₊ < arrangedWord x p i).card : ℝ) ≤
      (l / 2) * r := by
  classical
  have hsq := card_large_mul_sq_le_energy hr hε x p hT
  have hsum_sq := sum_rescaled_sq_eq x hsum hr.ne'
  have hbound : (∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2) ≤ C + 1 := by
    rw [hsum_sq]
    have hnum : smallDegreeEnergy (Finset.univ.sup x) x + 1 ≤ C * r ^ 2 + 1 := by
      linarith
    have h1 : (smallDegreeEnergy (Finset.univ.sup x) x + 1) / r ^ 2 ≤
        (C * r ^ 2 + 1) / r ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg r)
    have h2 : (C * r ^ 2 + 1) / r ^ 2 = C + 1 / r ^ 2 := by
      field_simp [hr.ne']
    have h3 : 1 / r ^ 2 ≤ 1 := by
      have hr2 : 1 ≤ r ^ 2 := by nlinarith [hr1]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < r ^ 2)]
      simpa using hr2
    linarith
  have hε2 : 0 < ε ^ 2 := by positivity
  have hcardε : (((Finset.range T).filter fun i => ⌊ε * r + 1⌋₊ < arrangedWord x p i).card : ℝ) *
      ε ^ 2 ≤ C + 1 := le_trans hsq hbound
  have hlε2 : 0 < l * ε ^ 2 := by positivity
  have hC1 : C + 1 ≤ (l / 2) * r * ε ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hrlarge hlε2.le
    have hcancel : (l * ε ^ 2) * (2 * (C + 1) / (l * ε ^ 2)) = 2 * (C + 1) := by
      field_simp [hl.ne', hε.ne']
    rw [hcancel] at hm
    nlinarith
  have hcardε' : (((Finset.range T).filter fun i => ⌊ε * r + 1⌋₊ < arrangedWord x p i).card : ℝ) *
      ε ^ 2 ≤ (l / 2) * r * ε ^ 2 := le_trans hcardε hC1
  have hε2ne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
  calc
    (((Finset.range T).filter fun i => ⌊ε * r + 1⌋₊ < arrangedWord x p i).card : ℝ)
        = ((((Finset.range T).filter fun i => ⌊ε * r + 1⌋₊ < arrangedWord x p i).card : ℝ) *
            ε ^ 2) / ε ^ 2 := by
          field_simp [hε2ne]
    _ ≤ ((l / 2) * r * ε ^ 2) / ε ^ 2 := div_le_div_of_nonneg_right hcardε' hε2.le
    _ = (l / 2) * r := by field_simp [hε2ne]

/-- At two uniform times the rescaled distance of a rotated word is close to its cutoff, where the small
cycles count for `(a + 1) / 2` times the variation of the residuals. -/
theorem exists_eventually_measure_wordCode_sub_parityCutoff_le (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j) {a : ℝ} (ha : 0 ≤ a)
    (hloc : ∀ η : ℝ, 0 < η → ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ᶠ j in atTop,
      ν j {x | ¬ (c * r j ^ 2 ≤ smallDegreeEnergy (Finset.univ.sup x) x ∧
        smallDegreeEnergy (Finset.univ.sup x) x ≤ C * r j ^ 2)} ≤ ENNReal.ofReal η)
    (hbias : ∀ τ η : ℝ, 0 < τ → 0 < η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ᶠ j in atTop,
      ν j {x | τ * r j ^ 2 < |smallSlotBias a ⌊ε * r j + 1⌋₊ x|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {l η : ℝ} (hl : 0 < l) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ j in atTop,
      (arrangedLaw (ν j)).prod (volume : Measure (I × I))
        {w | l < |wordCode (N j) (r j) (rotatedWord (m j) w.1) 0 w.2 -
          cutoffCode distCost ((a + 1) / 2) ε (wordPath (N j) (r j) (rotatedWord (m j) w.1))
            (min w.2.1 w.2.2) (max w.2.1 w.2.2)|} ≤ ENNReal.ofReal η := by
  classical
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨c, C, hcpos, hcC, hloc_ev⟩ := hloc (η / 4) hη4
  have hη8 : 0 < η / 8 := by positivity
  obtain ⟨εs, τ, R, hεs_pos, hτ_pos, _, hslot_est⟩ :=
    measure_record_slotError_le (a := a) (c := c) (C := C) (δ := l / 8) (η := η / 8)
      ha hcpos hcC (by positivity) hη8
  obtain ⟨εbias, hεbias_pos, hbias_ev⟩ := hbias τ (η / 4) hτ_pos hη4
  let ε₀ : ℝ := min (l / (16 * (1 + a))) (min (εs / 2) εbias)
  have hε₀_pos : 0 < ε₀ := by
    dsimp [ε₀]
    apply lt_min
    · have h1a : 0 < 1 + a := by linarith
      exact div_pos hl (mul_pos (by norm_num) h1a)
    · apply lt_min
      · exact div_pos hεs_pos (by norm_num)
      · exact hεbias_pos
  refine ⟨ε₀, hε₀_pos, ?_⟩
  intro ε hε hεlt
  have hε_bound : ε < l / (16 * (1 + a)) := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε_εs : ε < εs / 2 :=
    lt_of_lt_of_le hεlt
      (le_trans (min_le_right (l / (16 * (1 + a))) (min (εs / 2) εbias))
        (min_le_left (εs / 2) εbias))
  have hε_bias : ε < εbias :=
    lt_of_lt_of_le hεlt
      (le_trans (min_le_right (l / (16 * (1 + a))) (min (εs / 2) εbias))
        (min_le_right (εs / 2) εbias))
  let Rmax : ℝ := max 1 (max R (max (1 / ε) (2 * (C + 1) / (l * ε ^ 2))))
  have hR1max : (1 : ℝ) ≤ Rmax := le_max_left _ _
  have hRmax : R ≤ Rmax := le_trans (le_max_left R _) (le_max_right (1 : ℝ) _)
  have hinvmax : 1 / ε ≤ Rmax :=
    le_trans (le_trans (le_max_left (1 / ε) _) (le_max_right R _)) (le_max_right (1 : ℝ) _)
  have hlrgmax : 2 * (C + 1) / (l * ε ^ 2) ≤ Rmax :=
    le_trans (le_trans (le_max_right (1 / ε) _) (le_max_right R _)) (le_max_right (1 : ℝ) _)
  filter_upwards [hr.eventually (eventually_ge_atTop Rmax), hloc_ev,
    hbias_ev ε hε (le_of_lt hε_bias)] with j hRj hlocj hbiasj
  let n : ℕ := N j
  let rj : ℝ := r j
  let B : ℕ := ⌊ε * rj + 1⌋₊
  change (arrangedLaw (ν j)).prod (volume : Measure (I × I))
    {w | l < |wordCode n rj (rotatedWord (m j) w.1) 0 w.2 -
      cutoffCode distCost ((a + 1) / 2) ε (wordPath n rj (rotatedWord (m j) w.1))
        (min w.2.1 w.2.2) (max w.2.1 w.2.2)|} ≤ ENNReal.ofReal η
  have hR1j : 1 ≤ rj := le_trans hR1max hRj
  have hRRj : R ≤ rj := le_trans hRmax hRj
  have hRinvj : 1 / ε ≤ rj := le_trans hinvmax hRj
  have hRlargej : 2 * (C + 1) / (l * ε ^ 2) ≤ rj := le_trans hlrgmax hRj
  have hrpos : 0 < rj := lt_of_lt_of_le zero_lt_one hR1j
  have hNpos : 0 < n := by
    by_contra hn0
    have hn_eq : n = 0 := Nat.eq_zero_of_not_pos hn0
    have hzero : ν j {x : Fin n → ℕ | ¬ (∑ i, x i + 1 = n)} = 0 := by
      have := ae_iff.mp (hsum j)
      simpa only [n] using this
    have huniv : {x : Fin n → ℕ | ¬ (∑ i, x i + 1 = n)} = univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      have hs : 0 ≤ ∑ i, x i := Nat.zero_le _
      omega
    rw [huniv, measure_univ] at hzero
    exact one_ne_zero hzero
  have hBdiv : (B : ℝ) / rj ≤ 2 * ε := by
    have hfloor := Nat.floor_le (by positivity : (0 : ℝ) ≤ ε * rj + 1)
    have h1 : 1 ≤ ε * rj := by
      have hm := mul_le_mul_of_nonneg_left hRinvj hε.le
      have hcancel : ε * (1 / ε) = 1 := by field_simp [hε.ne']
      linarith
    rw [div_le_iff₀ hrpos]
    nlinarith
  have hB_εs : (B : ℝ) ≤ εs * rj := by
    have hm := mul_le_mul_of_nonneg_right hBdiv hrpos.le
    rw [div_mul_cancel₀ _ hrpos.ne'] at hm
    have h2 : 2 * ε ≤ εs := by linarith
    have hm2 := mul_le_mul_of_nonneg_right h2 hrpos.le
    linarith
  have hεa : 2 * (1 + a) * ε < l / 8 := by
    have h1a : 0 < 1 + a := by linarith
    have hm := mul_lt_mul_of_pos_left hε_bound (by positivity : (0 : ℝ) < 2 * (1 + a))
    have hcancel : (2 * (1 + a)) * (l / (16 * (1 + a))) = l / 8 := by
      field_simp [h1a.ne']
      norm_num
    rw [hcancel] at hm
    linarith
  have hB_l : (1 + a) * (B : ℝ) ≤ (l / 4) * rj := by
    have h1a : 0 < 1 + a := by linarith
    have hm := mul_le_mul_of_nonneg_right hBdiv hrpos.le
    rw [div_mul_cancel₀ _ hrpos.ne'] at hm
    have h1 : (1 + a) * (B : ℝ) ≤ (1 + a) * (2 * ε * rj) :=
      mul_le_mul_of_nonneg_left hm h1a.le
    have h2 : (1 + a) * (2 * ε * rj) = (2 * (1 + a) * ε) * rj := by ring
    have h3 : (2 * (1 + a) * ε) * rj ≤ (l / 4) * rj :=
      mul_le_mul_of_nonneg_right (by linarith) hrpos.le
    rw [h2] at h1
    exact le_trans h1 h3
  let L : ℝ := (l / 2) * rj
  have hL_pos : 0 < L := by
    dsimp [L]
    exact mul_pos (half_pos hl) hrpos
  have hB_L : (1 + a) * (B : ℝ) ≤ L / 2 := by
    dsimp [L]
    linarith
  let Good : Set (Fin n → ℕ) :=
    {x | (∑ i, x i) + 1 = n ∧
      c * rj ^ 2 ≤ smallDegreeEnergy (Finset.univ.sup x) x ∧
      smallDegreeEnergy (Finset.univ.sup x) x ≤ C * rj ^ 2 ∧
      |smallSlotBias a B x| ≤ τ * rj ^ 2}
  have hGoodc : ν j Goodᶜ ≤ ENNReal.ofReal (η / 2) := by
    let Ssum : Set (Fin n → ℕ) := {x | ¬ ((∑ i, x i) + 1 = n)}
    let Sloc : Set (Fin n → ℕ) :=
      {x | ¬ (c * rj ^ 2 ≤ smallDegreeEnergy (Finset.univ.sup x) x ∧
        smallDegreeEnergy (Finset.univ.sup x) x ≤ C * rj ^ 2)}
    let Sbias : Set (Fin n → ℕ) := {x | τ * rj ^ 2 < |smallSlotBias a B x|}
    have hSsum : ν j Ssum = 0 := by
      have := ae_iff.mp (hsum j)
      simpa [Ssum, n] using this
    have hlocj' : ν j Sloc ≤ ENNReal.ofReal (η / 4) := by
      simpa [Sloc] using hlocj
    have hbiasj' : ν j Sbias ≤ ENNReal.ofReal (η / 4) := by
      simpa [Sbias] using hbiasj
    have hsub : Goodᶜ ⊆ Ssum ∪ Sloc ∪ Sbias := by
      intro x hx
      have hxnot : x ∉ Good := by simpa using hx
      by_cases hA : (∑ i, x i) + 1 = n
      · by_cases hB : c * rj ^ 2 ≤ smallDegreeEnergy (Finset.univ.sup x) x ∧
            smallDegreeEnergy (Finset.univ.sup x) x ≤ C * rj ^ 2
        · by_cases hC : |smallSlotBias a B x| ≤ τ * rj ^ 2
          · exfalso
            exact hxnot (by simp [Good]; exact ⟨hA, hB.1, hB.2, hC⟩)
          · have hC' : τ * rj ^ 2 < |smallSlotBias a B x| := not_le.mp hC
            exact Or.inr (by simpa [Sbias] using hC')
        · exact Or.inl (Or.inr (by simpa [Sloc] using hB))
      · exact Or.inl (Or.inl (by simpa [Ssum] using hA))
    calc
      ν j Goodᶜ ≤ ν j (Ssum ∪ Sloc ∪ Sbias) := measure_mono hsub
      _ ≤ ν j (Ssum ∪ Sloc) + ν j Sbias := measure_union_le _ _
      _ ≤ (ν j Ssum + ν j Sloc) + ν j Sbias :=
            add_le_add (measure_union_le Ssum Sloc) (le_refl _)
      _ ≤ (0 + ENNReal.ofReal (η / 4)) + ENNReal.ofReal (η / 4) := by
            exact add_le_add (add_le_add hSsum.le hlocj') hbiasj'
      _ = ENNReal.ofReal (η / 2) := by
            rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
  have hInner : ∀ x : Fin n → ℕ, x ∈ Good →
      uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
        {q | L < |smallParityError a B
          (arrangedWord x (rotatePerm q.1 (m j x q.1)))
          (min q.2.1 q.2.2 : Fin n) (max q.2.1 q.2.2 : Fin n)|} ≤
        ENNReal.ofReal (η / 4) := by
    intro x hx
    have hx' : (∑ i, x i) + 1 = n ∧
        c * rj ^ 2 ≤ smallDegreeEnergy (Finset.univ.sup x) x ∧
        smallDegreeEnergy (Finset.univ.sup x) x ≤ C * rj ^ 2 ∧
        |smallSlotBias a B x| ≤ τ * rj ^ 2 := by
      simpa [Good] using hx
    obtain ⟨hsumx, hloclo, hlochi, hbiasx⟩ := hx'
    have hpar := measure_smallParityError_rotate_le (m := n) x hsumx
      (fun p => m j x p) (a := a) (l := L) ha hL_pos (B := B) hB_L
    have hslotx := hslot_est n x rj B hRRj hsumx hloclo hlochi hB_εs hbiasx
    have hL4 : L / 4 = (l / 8) * rj := by dsimp [L]; ring
    calc
      uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
          {q | L < |smallParityError a B
            (arrangedWord x (rotatePerm q.1 (m j x q.1)))
            (min q.2.1 q.2.2 : Fin n) (max q.2.1 q.2.2 : Fin n)|}
          ≤ 2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
              {p | ∃ i k : ℕ, L / 4 <
                |windowSum B (slotError a) (arrangedRecords x p) i k|} := hpar
      _ = 2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
              {p | ∃ i k : ℕ, (l / 8) * rj <
                |windowSum B (slotError a) (arrangedRecords x p) i k|} := by rw [hL4]
      _ ≤ 2 * ENNReal.ofReal (η / 8) := by gcongr
      _ = ENNReal.ofReal (η / 4) := by
            rw [two_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
  let A : Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × Fin n × Fin n) :=
    {q | q.1.1 ∈ Good ∧
      L < |smallParityError a B (arrangedWord q.1.1 (rotatePerm q.1.2 (m j q.1.1 q.1.2)))
        (min q.2.1 q.2.2 : Fin n) (max q.2.1 q.2.2 : Fin n)|}
  let Lifted : Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) :=
    {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1 ∧
      (w.1, floorFin n hNpos w.2.1, floorFin n hNpos w.2.2) ∈ A}
  have hInt_le : (∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
      {q | ((x, q.1), q.2.1, q.2.2) ∈ A} ∂ν j) ≤ ENNReal.ofReal (η / 4) := by
    have hf_le : ∀ x : Fin n → ℕ,
        uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
          {q | ((x, q.1), q.2.1, q.2.2) ∈ A} ≤ ENNReal.ofReal (η / 4) := by
      intro x
      by_cases hx : x ∈ Good
      · have hset : {q : Equiv.Perm (Fin n) × Fin n × Fin n |
            ((x, q.1), q.2.1, q.2.2) ∈ A} =
            {q | L < |smallParityError a B (arrangedWord x (rotatePerm q.1 (m j x q.1)))
              (min q.2.1 q.2.2 : Fin n) (max q.2.1 q.2.2 : Fin n)|} := by
          ext q
          simp [A, hx]
        rw [hset]
        exact hInner x hx
      · have hset : {q : Equiv.Perm (Fin n) × Fin n × Fin n |
            ((x, q.1), q.2.1, q.2.2) ∈ A} = ∅ := by
          ext q
          simp [A, hx]
        rw [hset]
        simp
    calc
      (∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
          {q | ((x, q.1), q.2.1, q.2.2) ∈ A} ∂ν j)
          ≤ ∫⁻ _x, ENNReal.ofReal (η / 4) ∂ν j := lintegral_mono hf_le
      _ = ENNReal.ofReal (η / 4) := by simp
  have hLifted_le : (arrangedLaw (ν j)).prod (volume : Measure (I × I)) Lifted ≤
      ENNReal.ofReal (η / 4) := by
    have hfloor := prod_volume_floor_apply (n := n) hNpos (ν j) A
    have heq : (arrangedLaw (ν j)).prod (volume : Measure (I × I)) Lifted =
        ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
          {q | ((x, q.1), q.2.1, q.2.2) ∈ A} ∂ν j := by
      simpa [Lifted] using hfloor
    rw [heq]
    exact hInt_le
  let E0 : Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) :=
    {w | l < |wordCode n rj (rotatedWord (m j) w.1) 0 w.2 -
      cutoffCode distCost ((a + 1) / 2) ε (wordPath n rj (rotatedWord (m j) w.1))
        (min w.2.1 w.2.2) (max w.2.1 w.2.2)|}
  change (arrangedLaw (ν j)).prod (volume : Measure (I × I)) E0 ≤ ENNReal.ofReal η
  have hboundary_zero : (arrangedLaw (ν j)).prod (volume : Measure (I × I))
      {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)} = 0 := prod_volume_boundary_zero (ν j)
  have hE_boundary : (arrangedLaw (ν j)).prod (volume : Measure (I × I)) E0 ≤
      (arrangedLaw (ν j)).prod (volume : Measure (I × I))
        (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) := by
    have hsub : E0 ⊆ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) ∪
        {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)} := by
      intro w hw
      by_cases hg : (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1
      · exact Or.inl ⟨hw, hg⟩
      · exact Or.inr hg
    calc
      (arrangedLaw (ν j)).prod (volume : Measure (I × I)) E0
          ≤ (arrangedLaw (ν j)).prod (volume : Measure (I × I))
              ((E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) ∪
                {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)}) := measure_mono hsub
      _ ≤ (arrangedLaw (ν j)).prod (volume : Measure (I × I))
              (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) +
            (arrangedLaw (ν j)).prod (volume : Measure (I × I))
              {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)} := measure_union_le _ _
      _ = (arrangedLaw (ν j)).prod (volume : Measure (I × I))
              (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) := by
            rw [hboundary_zero, add_zero]
  have hsub_contain : E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1} ⊆
      Lifted ∪ {w | w.1.1 ∉ Good} := by
    intro w hw
    have hE0w : w ∈ E0 := hw.1
    have hz1 : (w.2.1 : ℝ) < 1 := hw.2.1
    have hz2 : (w.2.2 : ℝ) < 1 := hw.2.2
    by_cases hGood : w.1.1 ∈ Good
    · left
      refine ⟨hz1, hz2, hGood, ?_⟩
      have hG : (∑ i, w.1.1 i) + 1 = n ∧
          c * rj ^ 2 ≤ smallDegreeEnergy (Finset.univ.sup w.1.1) w.1.1 ∧
          smallDegreeEnergy (Finset.univ.sup w.1.1) w.1.1 ≤ C * rj ^ 2 ∧
          |smallSlotBias a B w.1.1| ≤ τ * rj ^ 2 := by
        simpa [Good] using hGood
      obtain ⟨hxsum, _, hEle, _⟩ := hG
      let k := rotatedWord (m j) w.1
      let s := min w.2.1 w.2.2
      let t := max w.2.1 w.2.2
      let S := ⌊(n : ℝ) * (s : ℝ)⌋₊
      let T := ⌊(n : ℝ) * (t : ℝ)⌋₊
      have hst : s ≤ t := min_le_max
      have hTle : T ≤ n := floor_mul_le_n n t
      have hE0' : l < |wordLoopDist k S T / rj -
          cutoffCode distCost ((a + 1) / 2) ε (wordPath n rj k) s t| := by
        simpa [E0, k, s, t, S, T, wordCode_zero] using hE0w
      have hdet := abs_wordLoopDist_sub_parityCutoffCode_le n hrpos a k hst hε hTle
      have hsp_gt : L < |smallParityError a B k S T| := by
        by_contra hnot
        have hleL : |smallParityError a B k S T| ≤ L := le_of_not_gt hnot
        have hlt_div : l < (|smallParityError a B k S T| +
            (((Finset.range T).filter fun i => B < k i).card : ℝ)) / rj :=
          lt_of_lt_of_le hE0' hdet
        have hmul : l * rj < |smallParityError a B k S T| +
            (((Finset.range T).filter fun i => B < k i).card : ℝ) := by
          have hm := mul_lt_mul_of_pos_right hlt_div hrpos
          rwa [div_mul_cancel₀ _ hrpos.ne'] at hm
        have hcard_gt : (l / 2) * rj <
            (((Finset.range T).filter fun i => B < k i).card : ℝ) := by
          dsimp [L] at hleL
          linarith
        have hcard_le : (((Finset.range T).filter fun i => B < k i).card : ℝ) ≤
            (l / 2) * rj := by
          have hcard := card_large_le_of_energy (n := n) (r := rj) (ε := ε) (l := l) (C := C)
            hrpos hR1j hε hl (x := w.1.1) (p := rotatePerm w.1.2 (m j w.1.1 w.1.2))
            (T := T) hTle hxsum hEle hRlargej
          simpa [k, rotatedWord] using hcard
        linarith
      have hSfin : S = ((min (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n) : ℕ) := by
        simpa only [S, s] using floor_mul_min_fin (n := n) hNpos (z := w.2) ⟨hz1, hz2⟩
      have hTfin : T = ((max (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n) : ℕ) := by
        simpa only [T, t] using floor_mul_max_fin (n := n) hNpos (z := w.2) ⟨hz1, hz2⟩
      rw [hSfin, hTfin] at hsp_gt
      simpa [k, rotatedWord] using hsp_gt
    · right
      exact hGood
  have hmeas_fst : (arrangedLaw (ν j)).prod (volume : Measure (I × I))
      {w | w.1.1 ∉ Good} = ν j Goodᶜ := by
    have h := prod_volume_preimage_fst_apply (n := n) (ν j) Goodᶜ
    simpa [Set.mem_compl_iff] using h
  calc
    (arrangedLaw (ν j)).prod (volume : Measure (I × I)) E0
        ≤ (arrangedLaw (ν j)).prod (volume : Measure (I × I))
            (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) := hE_boundary
    _ ≤ (arrangedLaw (ν j)).prod (volume : Measure (I × I))
            (Lifted ∪ {w | w.1.1 ∉ Good}) := measure_mono hsub_contain
    _ ≤ (arrangedLaw (ν j)).prod (volume : Measure (I × I)) Lifted +
          (arrangedLaw (ν j)).prod (volume : Measure (I × I)) {w | w.1.1 ∉ Good} :=
        measure_union_le _ _
    _ = (arrangedLaw (ν j)).prod (volume : Measure (I × I)) Lifted + ν j Goodᶜ := by
        rw [hmeas_fst]
    _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 2) :=
        add_le_add hLifted_le hGoodc
    _ = ENNReal.ofReal (3 * η / 4) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal η := by
        apply ENNReal.ofReal_le_ofReal
        nlinarith

end LevyMaps
