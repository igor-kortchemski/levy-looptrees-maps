module

public import LevyMaps.Proofs.Theorem12.PairCodes
public import LevyMaps.Proofs.Theorem12.WordCutoff

/-!
# The codes of a rotated random word at uniform times are close to those of its path with a cutoff
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]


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

private lemma volume_floorFin_eq {n : ℕ} (hn : 0 < n) (a : Fin n) :
    (volume : Measure I) {z : I | (z : ℝ) < 1 ∧ floorFin n hn z = a} =
      ENNReal.ofReal ((n : ℝ)⁻¹) := by
  have hset : {z : I | (z : ℝ) < 1 ∧ floorFin n hn z = a} =
      Set.Ico (finLo n hn a) (finHi n hn a) := by
    ext z
    exact lt_one_and_floorFin_eq_iff hn a z
  rw [hset, unitInterval.volume_Ico]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hdiff : ((finHi n hn a : I) : ℝ) - ((finLo n hn a : I) : ℝ) = (n : ℝ)⁻¹ := by
    simp only [finHi, finLo]
    field_simp [hnpos.ne']
    ring
  rw [hdiff]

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

private lemma arrangedLaw_apply_lintegral {n : ℕ} (ν : Measure (Fin n → ℕ))
    (S : Set ((Fin n → ℕ) × Equiv.Perm (Fin n))) :
    arrangedLaw ν S = ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n)))
      (Prod.mk x ⁻¹' S) ∂ν := by
  rw [arrangedLaw, Measure.prod_apply (MeasurableSet.of_discrete)]

open scoped Classical in
private lemma prod_volume_preimage_fst_apply {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν] (S : Set (Fin n → ℕ)) :
    ((arrangedLaw ν).prod (volume : Measure (I × I))) {w | w.1.1 ∈ S} = ν S := by
  have h : {w : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) | w.1.1 ∈ S} =
      {ω : (Fin n → ℕ) × Equiv.Perm (Fin n) | ω.1 ∈ S} ×ˢ (univ : Set (I × I)) := by
    ext w; simp
  rw [h, Measure.prod_prod, arrangedLaw_preimage_fst, volume_I_prod_univ, mul_one]

open scoped Classical in
private lemma prod_volume_large_le {n : ℕ} (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν]
    (Q : (Fin n → ℕ) → Prop)
    (L : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) → Prop)
    (hLQ : ∀ᵐ x ∂ν, ∀ p z, L ((x, p), z) → Q x) :
    ((arrangedLaw ν).prod (volume : Measure (I × I))) {w | L w} ≤
      arrangedLaw ν {ω | Q ω.1} := by
  classical
  let N : Set (Fin n → ℕ) := {x | ¬ (∀ p z, L ((x, p), z) → Q x)}
  have hN : ν N = 0 := by
    have := ae_iff.mp hLQ
    simpa [N] using this
  have hsub : {w : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) | L w} ⊆
      {w | Q w.1.1} ∪ {w | w.1.1 ∈ N} := by
    intro w hw
    by_cases hQ : Q w.1.1
    · exact Or.inl hQ
    · right
      by_contra hmem
      have hP : ∀ p z, L ((w.1.1, p), z) → Q w.1.1 := by
        by_contra hnotP
        exact hmem (by simpa [N] using hnotP)
      exact hQ (hP w.1.2 w.2 hw)
  calc
    ((arrangedLaw ν).prod (volume : Measure (I × I))) {w | L w}
        ≤ ((arrangedLaw ν).prod (volume : Measure (I × I)))
            ({w | Q w.1.1} ∪ {w | w.1.1 ∈ N}) := measure_mono hsub
    _ ≤ ((arrangedLaw ν).prod (volume : Measure (I × I))) {w | Q w.1.1} +
          ((arrangedLaw ν).prod (volume : Measure (I × I))) {w | w.1.1 ∈ N} :=
          measure_union_le _ _
    _ = ν {x | Q x} + ν N := by
          have hset : {w : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) | Q w.1.1} =
              {w | w.1.1 ∈ {x : Fin n → ℕ | Q x}} := by
            ext w; simp
          rw [hset, prod_volume_preimage_fst_apply ν {x | Q x},
            prod_volume_preimage_fst_apply ν N]
    _ = ν {x | Q x} := by rw [hN, add_zero]
    _ = arrangedLaw ν {ω | Q ω.1} := by
          have hset : {ω : (Fin n → ℕ) × Equiv.Perm (Fin n) | Q ω.1} =
              {ω | ω.1 ∈ {x : Fin n → ℕ | Q x}} := by ext ω; simp
          rw [hset, arrangedLaw_preimage_fst]

open scoped Classical in
private lemma prod_volume_small_le {n : ℕ} (hn : 0 < n) (ν : Measure (Fin n → ℕ))
    [IsProbabilityMeasure ν]
    (P : (Fin n → ℕ) → Equiv.Perm (Fin n) → Fin n → Fin n → Prop)
    (E : (Fin n → ℕ) → Equiv.Perm (Fin n) → Prop)
    (c : ℝ)
    (hP : ∀ᵐ x ∂ν, uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
      {q | P x q.1 q.2.1 q.2.2} ≤
      ENNReal.ofReal c + 2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
        {p | E x p}) :
    ((arrangedLaw ν).prod (volume : Measure (I × I)))
      {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1 ∧
        P w.1.1 w.1.2 (floorFin n hn w.2.1) (floorFin n hn w.2.2)} ≤
      ENNReal.ofReal c + 2 * arrangedLaw ν {ω | E ω.1 ω.2} := by
  classical
  have hA : ((arrangedLaw ν).prod (volume : Measure (I × I)))
      {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1 ∧
        P w.1.1 w.1.2 (floorFin n hn w.2.1) (floorFin n hn w.2.2)} =
      ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
        {q | P x q.1 q.2.1 q.2.2} ∂ν := by
    have h := prod_volume_floor_apply (n := n) hn ν
      {q : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × Fin n × Fin n) |
        P q.1.1 q.1.2 q.2.1 q.2.2}
    simpa using h
  rw [hA]
  have hmeas1 : Measurable (fun _ : Fin n → ℕ => ENNReal.ofReal c) :=
    measurable_of_countable _
  have hmeas2 : Measurable (fun x : Fin n → ℕ =>
      uniformOn (univ : Set (Equiv.Perm (Fin n))) {p | E x p}) :=
    measurable_of_countable _
  calc
    ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
        {q | P x q.1 q.2.1 q.2.2} ∂ν
        ≤ ∫⁻ x, (ENNReal.ofReal c + 2 * uniformOn (univ : Set (Equiv.Perm (Fin n)))
            {p | E x p}) ∂ν := lintegral_mono_ae hP
    _ = (∫⁻ x, ENNReal.ofReal c ∂ν) +
          ∫⁻ x, 2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) {p | E x p} ∂ν := by
          rw [lintegral_add_left hmeas1]
    _ = ENNReal.ofReal c + 2 *
          ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n))) {p | E x p} ∂ν := by
          rw [lintegral_const, measure_univ, mul_one, lintegral_const_mul _ hmeas2]
    _ = ENNReal.ofReal c + 2 * arrangedLaw ν {ω | E ω.1 ω.2} := by
          have hEint : ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n)))
                {p | E x p} ∂ν = arrangedLaw ν {ω | E ω.1 ω.2} := by
            rw [arrangedLaw_apply_lintegral ν {ω | E ω.1 ω.2}]
            apply lintegral_congr
            intro x
            congr 1
          rw [hEint]

private lemma wordCode_zero (n : ℕ) (r : ℝ) (k : ℕ → ℕ) (z : I × I) :
    wordCode n r k 0 z = wordLoopDist k
      ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊ ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊ / r := by
  simp [wordCode]

private lemma wordCode_one (n : ℕ) (r : ℝ) (k : ℕ → ℕ) (z : I × I) :
    wordCode n r k 1 z = wordLabelVar k
      ⌊(n : ℝ) * (min z.1 z.2 : I)⌋₊ ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊ / r := by
  simp [wordCode]

private lemma pathCutoffCode_zero (ε : ℝ) (f : D 1 ℝ) (z : I × I) :
    pathCutoffCode ε f 0 z =
      cutoffCode distCost (1 / 2) ε f (min z.1 z.2) (max z.1 z.2) := by
  simp [pathCutoffCode]

private lemma pathCutoffCode_one (ε : ℝ) (f : D 1 ℝ) (z : I × I) :
    pathCutoffCode ε f 1 z =
      cutoffCode varCost (1 / 3) ε f (min z.1 z.2) (max z.1 z.2) := by
  simp [pathCutoffCode]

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

open scoped Classical in
private theorem rotated_dist_aux {n : ℕ} (hNpos : 0 < n)
    (ν : Measure (Fin n → ℕ)) [IsProbabilityMeasure ν]
    {r : ℝ} (hrpos : 0 < r)
    (hsum : ∀ᵐ x ∂ν, ∑ i, x i + 1 = n)
    {d : ℕ} (hD2 : 2 ≤ d)
    (hdeg : ∀ᵐ x ∂ν, ∀ i, x i ≤ 1 ∨ d ≤ x i)
    (m : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ)
    {l η lam c A κ ε : ℝ} (_hl : 0 < l) (hηpos : 0 < η)
    (hlam : 0 < lam) (hlam_eq : lam = l / 4) (hcpos : 0 < c) (hκpos : 0 < κ) (hApos : 0 < A)
    (henergy : ∀ {q : ℕ} (y : Fin q → ℝ),
      ENNReal.ofReal c ≤ uniformOn (univ : Set (Equiv.Perm (Fin q)))
        {p | ∃ t : I, √((∑ i, y i ^ 2) / 8) ≤
          |permutedPath y p t - (∑ i, y i) / 2|})
    (hr_mean : 1 / (2 * r) ≤ A)
    (hsupκj : arrangedLaw ν {ω | ∃ u : I, κ / 2 < |arrangedPath r ω u|} ≤
      ENNReal.ofReal (η / 16))
    (hsupEj : arrangedLaw ν {ω | ∃ u : I, A < |arrangedPath r ω u|} ≤
      ENNReal.ofReal (c * η / 2))
    {B : ℕ} (hB : B = ⌊ε * r + 1⌋₊) (hBdiv : (B : ℝ) / r ≤ 2 * ε)
    (hε : 0 < ε) (hε_lam : ε < lam / 12)
    (hε_eta : ε < (η / 4) * lam ^ 2 / (1152 * κ))
    (hR4r : 32 * A ^ 2 / (lam * ε ^ 2) ≤ r)
    (hl_ge : lam * r / 2 ≤ lam * r - κ * r / (2 * ((d : ℝ) - 1))) :
    ((arrangedLaw ν).prod (volume : Measure (I × I)))
      {w | l < |wordCode n r (rotatedWord m w.1) 0 w.2 -
        pathCutoffCode ε (wordPath n r (rotatedWord m w.1)) 0 w.2|} ≤ ENNReal.ofReal η := by
    classical
    let μ : Measure (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) :=
      (arrangedLaw ν).prod (volume : Measure (I × I))
    have hae_hsum : ∀ᵐ w ∂μ, ∑ i, w.1.1 i + 1 = n := by
      have hzero : μ {w | ¬ (∑ i, w.1.1 i + 1 = n)} = 0 := by
        have hv : ν {x : Fin n → ℕ | ¬ (∑ i, x i + 1 = n)} = 0 := by
          have := ae_iff.mp hsum
          simpa only using this
        have hset : {w : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) |
              ¬ (∑ i, w.1.1 i + 1 = n)} =
            {w | w.1.1 ∈ {x : Fin n → ℕ | ¬ (∑ i, x i + 1 = n)}} := by
          ext w; simp
        rw [hset]
        have h := prod_volume_preimage_fst_apply ν {x : Fin n → ℕ | ¬ (∑ i, x i + 1 = n)}
        rw [show μ = ((arrangedLaw ν).prod (volume : Measure (I × I))) from rfl]
        rw [h, hv]
      exact ae_iff.mpr hzero
    change μ {w | l < |wordCode n (r) (rotatedWord (m) w.1) 0 w.2 -
      pathCutoffCode ε (wordPath n (r) (rotatedWord (m) w.1)) 0 w.2|} ≤ ENNReal.ofReal η
    let smallP : (Fin n → ℕ) → Equiv.Perm (Fin n) → Fin n → Fin n → Prop :=
      fun x p u v =>
        lam * r ≤ |smallDistanceError B
          (arrangedWord x (rotatePerm p (m x p))) (min u v : Fin n) (max u v : Fin n)|
    let Ex : (Fin n → ℕ) → Equiv.Perm (Fin n) → Prop :=
      fun x p => κ * r < recordExcess (arrangedRecords x p)
    let largeL : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) → Prop :=
      fun w => (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1 ∧
        lam * r < (((Finset.range ⌊(n : ℝ) * (max w.2.1 w.2.2 : I)⌋₊).filter
          fun i => B < rotatedWord (m) w.1 i).card : ℝ)
    let Q : (Fin n → ℕ) → Prop :=
      fun x => 32 * A ^ 2 < ∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2
    let smallSet : Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) :=
      {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1 ∧
        smallP w.1.1 w.1.2 (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2)}
    let largeSet : Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) := {w | largeL w}
    let lsmall : ℝ := lam * r - κ * r / (2 * ((d : ℝ) - 1))
    have hlpos : 0 < lsmall :=
      lt_of_lt_of_le (by positivity : 0 < lam * r / 2) hl_ge
    have hB_lt : (B : ℝ) < lam * r / 6 := by
      have hm := mul_le_mul_of_nonneg_right hBdiv hrpos.le
      have hcancel : ((B : ℝ) / r) * r = (B : ℝ) := div_mul_cancel₀ _ hrpos.ne'
      rw [hcancel] at hm
      have hεr : 2 * ε * r < 2 * (lam / 12) * r := by
        have := mul_lt_mul_of_pos_right hε_lam hrpos
        nlinarith
      nlinarith
    have hBfrac : (B : ℝ) ≤ lsmall / 3 := by
      linarith
    have hl_add : lsmall + (κ * r) / (2 * ((d : ℝ) - 1)) = lam * r := by
      dsimp [lsmall]
      exact sub_add_cancel _ _
    have hSmallCond : ∀ᵐ x ∂ν,
        uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
          {q | smallP x q.1 q.2.1 q.2.2} ≤
          ENNReal.ofReal (144 * (B : ℝ) * (κ * r) / lsmall ^ 2) +
            2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) {p | Ex x p} := by
      filter_upwards [hsum, hdeg] with x hx hxd
      have hx' : ∑ i, x i + 1 = n := by simpa only [Set.mem_ofPred_eq] using hx
      have h := measure_smallDistanceError_rotate_le (n := n) x hx' (fun p => m x p)
        (B := B) (D := d) hD2 hxd (K := κ * r) (l := lsmall) hlpos hBfrac
      simpa only [smallP, Ex, hl_add] using h
    have hC_le : 144 * (B : ℝ) * (κ * r) / lsmall ^ 2 ≤ η / 4 := by
      have hden_ge : (lam * r / 2) ^ 2 ≤ lsmall ^ 2 :=
        pow_le_pow_left₀ (by positivity) hl_ge 2
      have hnum : 0 ≤ 144 * (B : ℝ) * (κ * r) := by positivity
      have hdiv_le : 144 * (B : ℝ) * (κ * r) / lsmall ^ 2 ≤
          144 * (B : ℝ) * (κ * r) / (lam * r / 2) ^ 2 :=
        div_le_div_of_nonneg_left hnum (by positivity) hden_ge
      have hCeq : 144 * (B : ℝ) * (κ * r) / (lam * r / 2) ^ 2 =
          (576 * κ / lam ^ 2) * ((B : ℝ) / r) := by
        field_simp [hrpos.ne', hlam.ne']
        ring
      have hmul_le : (576 * κ / lam ^ 2) * ((B : ℝ) / r) ≤
          (576 * κ / lam ^ 2) * (2 * ε) := by
        gcongr
      have hεle : (576 * κ / lam ^ 2) * (2 * ε) ≤ η / 4 := by
        have hcoefpos : 0 < 1152 * κ / lam ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_left (le_of_lt hε_eta) hcoefpos.le
        have hleft : (1152 * κ / lam ^ 2) * ((η / 4) * lam ^ 2 / (1152 * κ)) = η / 4 := by
          field_simp [hκpos.ne', hlam.ne']
        have hright : (576 * κ / lam ^ 2) * (2 * ε) = (1152 * κ / lam ^ 2) * ε := by ring
        rw [hleft, ← hright] at hm
        exact hm
      calc
        144 * (B : ℝ) * (κ * r) / lsmall ^ 2
            ≤ 144 * (B : ℝ) * (κ * r) / (lam * r / 2) ^ 2 := hdiv_le
        _ = (576 * κ / lam ^ 2) * ((B : ℝ) / r) := hCeq
        _ ≤ (576 * κ / lam ^ 2) * (2 * ε) := hmul_le
        _ ≤ η / 4 := hεle
    have hSmallBound : μ smallSet ≤ ENNReal.ofReal (η / 2) := by
      have hs := prod_volume_small_le hNpos (ν) smallP Ex
        (144 * (B : ℝ) * (κ * r) / lsmall ^ 2) hSmallCond
      have hEx_le : 2 * arrangedLaw (ν) {ω | Ex ω.1 ω.2} ≤ ENNReal.ofReal (η / 4) := by
        have hRec := arrangedLaw_recordExcess_gt_le_sup (ν) (r := r) (κ := κ)
          hrpos hκpos (hsum)
        have hRec' : arrangedLaw (ν) {ω | Ex ω.1 ω.2} ≤
            2 * arrangedLaw (ν) {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|} := by
          simpa [Ex] using hRec
        have hsupκ' : arrangedLaw (ν) {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|} ≤
            ENNReal.ofReal (η / 16) := hsupκj
        calc
          2 * arrangedLaw (ν) {ω | Ex ω.1 ω.2}
              ≤ 2 * (2 * arrangedLaw (ν)
                  {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|}) := by gcongr
          _ = 4 * arrangedLaw (ν) {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|} := by
                have h22 : (2 : ENNReal) * 2 = 4 := by norm_num
                calc
                  2 * (2 * arrangedLaw (ν)
                        {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|})
                      = (2 * 2) * arrangedLaw (ν)
                          {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|} :=
                        (mul_assoc _ _ _).symm
                  _ = 4 * arrangedLaw (ν)
                          {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|} := by rw [h22]
          _ ≤ 4 * ENNReal.ofReal (η / 16) := by gcongr
          _ = ENNReal.ofReal (η / 4) := by
                rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
                congr 1
                ring
      calc
        μ smallSet ≤ ENNReal.ofReal (144 * (B : ℝ) * (κ * r) / lsmall ^ 2) +
              2 * arrangedLaw (ν) {ω | Ex ω.1 ω.2} := by
              simpa only [μ, smallSet] using hs
        _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by gcongr
        _ = ENNReal.ofReal (η / 2) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              ring
    have hLQ : ∀ᵐ x ∂ν, ∀ p z, largeL ((x, p), z) → Q x := by
      filter_upwards [hsum] with x hx
      intro p z hz
      dsimp [largeL] at hz
      have hTle : ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊ ≤ n := floor_mul_le_n n (max z.1 z.2)
      have hM : lam * r < (((Finset.range ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊).filter
          fun i => B < rotatedWord (m) (x, p) i).card : ℝ) := hz.2.2
      have hMgap := card_large_mul_sq_le_energy (n := n) hrpos hε x
        (rotatePerm p (m x p)) hTle
      have hMgap' : lam * r * ε ^ 2 <
          ∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2 := by
        have heps2 : 0 < ε ^ 2 := by positivity
        have hMeps := mul_lt_mul_of_pos_right hM heps2
        have hq : (((Finset.range ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊).filter
              fun i => B < rotatedWord (m) (x, p) i).card : ℝ) * ε ^ 2 ≤
            ∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2 := by
          have hq0 := hMgap
          rw [show ⌊ε * r + 1⌋₊ = B from hB.symm] at hq0
          dsimp only [rotatedWord]
          exact hq0
        exact lt_of_lt_of_le hMeps hq
      have hrge : 32 * A ^ 2 / (lam * ε ^ 2) ≤ r := hR4r
      have hlamε : 0 < lam * ε ^ 2 := by positivity
      have h32 : 32 * A ^ 2 ≤ lam * ε ^ 2 * r := by
        have hm := mul_le_mul_of_nonneg_left hrge hlamε.le
        have hcancel : (lam * ε ^ 2) * (32 * A ^ 2 / (lam * ε ^ 2)) = 32 * A ^ 2 := by
          field_simp [hlam.ne', hε.ne']
        rwa [hcancel] at hm
      have h32' : 32 * A ^ 2 ≤ lam * r * ε ^ 2 := by
        calc
          32 * A ^ 2 ≤ lam * ε ^ 2 * r := h32
          _ = lam * r * ε ^ 2 := by ring
      dsimp [Q]
      exact lt_of_le_of_lt h32' hMgap'
    have hLargeBound : μ largeSet ≤ ENNReal.ofReal (η / 2) := by
      have hQ := arrangedLaw_energy_cancel (ν) (c := c) (η := η) (r := r) (A := A)
        hcpos henergy hrpos hApos hr_mean (hsum) hsupEj
      have hQ' : arrangedLaw (ν) {ω | Q ω.1} ≤ ENNReal.ofReal (η / 2) := by
        simpa only [Q] using hQ
      calc
        μ largeSet = ((arrangedLaw (ν)).prod (volume : Measure (I × I))) {w | largeL w} := rfl
        _ ≤ arrangedLaw (ν) {ω | Q ω.1} := prod_volume_large_le (ν) Q largeL hLQ
        _ ≤ ENNReal.ofReal (η / 2) := hQ'
    let E0 : Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) :=
      {w | l < |wordCode n (r) (rotatedWord (m) w.1) 0 w.2 -
        pathCutoffCode ε (wordPath n (r) (rotatedWord (m) w.1)) 0 w.2|}
    have hE_sub_ae : {w : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) |
          w ∈ E0 ∧ (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}
        ≤ᵐ[μ] smallSet ∪ largeSet := by
      filter_upwards [hae_hsum] with w hw hwG
      have hwE0 : l < |wordCode n (r) (rotatedWord (m) w.1) 0 w.2 -
          pathCutoffCode ε (wordPath n (r) (rotatedWord (m) w.1)) 0 w.2| := hwG.1
      have hz1 : (w.2.1 : ℝ) < 1 := hwG.2.1
      have hz2 : (w.2.2 : ℝ) < 1 := hwG.2.2
      by_contra hnot
      have hnots : w ∉ smallSet := fun h => hnot (Or.inl h)
      have hnotl : w ∉ largeSet := fun h => hnot (Or.inr h)
      let k := rotatedWord (m) w.1
      let s := min w.2.1 w.2.2
      let t := max w.2.1 w.2.2
      let S := ⌊(n : ℝ) * (s : ℝ)⌋₊
      let T := ⌊(n : ℝ) * (t : ℝ)⌋₊
      have hst : s ≤ t := min_le_max
      have hTle : T ≤ n := by
        dsimp [T, t]
        exact floor_mul_le_n n (max w.2.1 w.2.2)
      have hdet := abs_wordLoopDist_sub_cutoffCode_le (n := n) hrpos k hst hε hTle
      have hword : wordCode n (r) k 0 w.2 = wordLoopDist k S T / r := by
        rw [wordCode_zero]
      have hpath : pathCutoffCode ε (wordPath n (r) k) 0 w.2 =
          cutoffCode distCost (1 / 2) ε (wordPath n (r) k) s t := by
        rw [pathCutoffCode_zero]
      have hE0' : l < |wordLoopDist k S T / r -
          cutoffCode distCost (1 / 2) ε (wordPath n (r) k) s t| := by
        rw [hword, hpath] at hwE0
        exact hwE0
      have hdet' : |wordLoopDist k S T / r -
          cutoffCode distCost (1 / 2) ε (wordPath n (r) k) s t| ≤
          (|smallDistanceError B k S T| +
            (((Finset.range T).filter fun i => B < k i).card : ℝ)) / r := by
        simpa only [← hB, S, T, k, s, t] using hdet
      have hsmall_lt : |smallDistanceError B k
          (min (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n)
          (max (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n)| < lam * r := by
        have hns : ¬ smallP w.1.1 w.1.2 (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) := by
          intro hp
          exact hnots ⟨hz1, hz2, hp⟩
        have hns' : ¬ lam * r ≤ |smallDistanceError B
            (arrangedWord w.1.1 (rotatePerm w.1.2 (m w.1.1 w.1.2)))
            (min (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n)
            (max (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n)| := by
          simpa only [smallP] using hns
        exact lt_of_not_ge hns'
      have hlarge_le : (((Finset.range T).filter fun i => B < k i).card : ℝ) ≤ lam * r := by
        have hnl : ¬ largeL w := fun h => hnotl h
        have hnl' : ¬ lam * r < (((Finset.range ⌊(n : ℝ) * (max w.2.1 w.2.2 : I)⌋₊).filter
            fun i => B < rotatedWord (m) w.1 i).card : ℝ) := by
          intro h
          exact hnl ⟨hz1, hz2, h⟩
        simpa only [T, t, k] using le_of_not_gt hnl'
      have hSfin : S = ((min (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n) : ℕ) := by
        simpa only [S, s] using floor_mul_min_fin (n := n) hNpos (z := w.2) ⟨hz1, hz2⟩
      have hTfin : T = ((max (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n) : ℕ) := by
        simpa only [T, t] using floor_mul_max_fin (n := n) hNpos (z := w.2) ⟨hz1, hz2⟩
      have hsmall_eq : smallDistanceError B k S T =
          smallDistanceError B (arrangedWord w.1.1 (rotatePerm w.1.2 (m w.1.1 w.1.2)))
            (min (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n)
            (max (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n) := by
        rw [hSfin, hTfin]
        rfl
      have hsmall_lt' : |smallDistanceError B k S T| < lam * r := by
        rw [hsmall_eq]
        exact hsmall_lt
      have hmul := mul_le_mul_of_nonneg_right hdet' hrpos.le
      have hcancel : ((|smallDistanceError B k S T| +
            (((Finset.range T).filter fun i => B < k i).card : ℝ)) / r) * r =
          |smallDistanceError B k S T| +
            (((Finset.range T).filter fun i => B < k i).card : ℝ) :=
        div_mul_cancel₀ _ hrpos.ne'
      rw [hcancel] at hmul
      have h2lam : 2 * lam = l / 2 := by rw [hlam_eq]; ring
      have hltnum : |smallDistanceError B k S T| +
            (((Finset.range T).filter fun i => B < k i).card : ℝ) < l * r := by
        nlinarith
      have hltprod : |wordLoopDist k S T / r -
            cutoffCode distCost (1 / 2) ε (wordPath n (r) k) s t| * r < l * r :=
        lt_of_le_of_lt hmul hltnum
      have hlt : |wordLoopDist k S T / r -
            cutoffCode distCost (1 / 2) ε (wordPath n (r) k) s t| < l :=
        lt_of_mul_lt_mul_right hltprod hrpos.le
      exact lt_asymm hE0' hlt
    have hE0_boundary : μ E0 ≤ μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) := by
      have hsub : E0 ⊆ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) ∪
          {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)} := by
        intro w hw
        by_cases hg : (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1
        · exact Or.inl ⟨hw, hg⟩
        · exact Or.inr hg
      have hzero : μ {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)} = 0 := by
        simpa only [μ] using prod_volume_boundary_zero (ν)
      calc
        μ E0 ≤ μ ((E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) ∪
            {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)}) := measure_mono hsub
        _ ≤ μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) +
              μ {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)} := measure_union_le _ _
        _ = μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) := by rw [hzero, add_zero]
    have hE0_small : μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) ≤
        μ smallSet + μ largeSet := by
      calc
        μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1})
            ≤ μ (smallSet ∪ largeSet) := measure_mono_ae hE_sub_ae
        _ ≤ μ smallSet + μ largeSet := measure_union_le _ _
    calc
      μ {w | l < |wordCode n (r) (rotatedWord (m) w.1) 0 w.2 -
          pathCutoffCode ε (wordPath n (r) (rotatedWord (m) w.1)) 0 w.2|}
          = μ E0 := rfl
      _ ≤ μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) := hE0_boundary
      _ ≤ μ smallSet + μ largeSet := hE0_small
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
            add_le_add hSmallBound hLargeBound
      _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring

open scoped Classical in
private theorem rotated_var_aux {n : ℕ} (hNpos : 0 < n)
    (ν : Measure (Fin n → ℕ)) [IsProbabilityMeasure ν]
    {r : ℝ} (hrpos : 0 < r)
    (hsum : ∀ᵐ x ∂ν, ∑ i, x i + 1 = n)
    (m : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ)
    {l η lam c A κ ε : ℝ} (_hl : 0 < l) (hηpos : 0 < η)
    (hlam : 0 < lam) (hlam_eq : lam = l / 4) (hcpos : 0 < c) (hκpos : 0 < κ) (hApos : 0 < A)
    (henergy : ∀ {q : ℕ} (y : Fin q → ℝ),
      ENNReal.ofReal c ≤ uniformOn (univ : Set (Equiv.Perm (Fin q)))
        {p | ∃ t : I, √((∑ i, y i ^ 2) / 8) ≤
          |permutedPath y p t - (∑ i, y i) / 2|})
    (hr_mean : 1 / (2 * r) ≤ A)
    (hsupκj : arrangedLaw ν {ω | ∃ u : I, κ / 2 < |arrangedPath r ω u|} ≤
      ENNReal.ofReal (η / 16))
    (hsupEj : arrangedLaw ν {ω | ∃ u : I, A < |arrangedPath r ω u|} ≤
      ENNReal.ofReal (c * η / 2))
    {B : ℕ} (hB : B = ⌊ε * r + 1⌋₊) (hB_le_lam : (B : ℝ) ≤ lam * r / 3)
    (hBdiv : (B : ℝ) / r ≤ 2 * ε)
    (hε : 0 < ε) (hε_eta : ε < (η / 4) * lam ^ 2 / (1152 * κ))
    (hR4r : 32 * A ^ 2 / (lam * ε ^ 2) ≤ r) :
    ((arrangedLaw ν).prod (volume : Measure (I × I)))
      {w | l < |wordCode n r (rotatedWord m w.1) 1 w.2 -
        pathCutoffCode ε (wordPath n r (rotatedWord m w.1)) 1 w.2|} ≤ ENNReal.ofReal η := by
    classical
    let μ : Measure (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) :=
      (arrangedLaw ν).prod (volume : Measure (I × I))
    have hae_hsum : ∀ᵐ w ∂μ, ∑ i, w.1.1 i + 1 = n := by
      have hzero : μ {w | ¬ (∑ i, w.1.1 i + 1 = n)} = 0 := by
        have hv : ν {x : Fin n → ℕ | ¬ (∑ i, x i + 1 = n)} = 0 := by
          have := ae_iff.mp hsum
          simpa only using this
        have hset : {w : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) |
              ¬ (∑ i, w.1.1 i + 1 = n)} =
            {w | w.1.1 ∈ {x : Fin n → ℕ | ¬ (∑ i, x i + 1 = n)}} := by
          ext w; simp
        rw [hset]
        have h := prod_volume_preimage_fst_apply ν {x : Fin n → ℕ | ¬ (∑ i, x i + 1 = n)}
        rw [show μ = ((arrangedLaw ν).prod (volume : Measure (I × I))) from rfl]
        rw [h, hv]
      exact ae_iff.mpr hzero
    change μ {w | l < |wordCode n (r) (rotatedWord (m) w.1) 1 w.2 -
      pathCutoffCode ε (wordPath n (r) (rotatedWord (m) w.1)) 1 w.2|} ≤ ENNReal.ofReal η
    let smallP : (Fin n → ℕ) → Equiv.Perm (Fin n) → Fin n → Fin n → Prop :=
      fun x p u v =>
        lam * r ≤ |smallVarianceError B
          (arrangedWord x (rotatePerm p (m x p))) (min u v : Fin n) (max u v : Fin n)|
    let Ex : (Fin n → ℕ) → Equiv.Perm (Fin n) → Prop :=
      fun x p => κ * r < recordExcess (arrangedRecords x p)
    let largeL : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) → Prop :=
      fun w => (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1 ∧
        lam * r < (((Finset.range ⌊(n : ℝ) * (max w.2.1 w.2.2 : I)⌋₊).filter
          fun i => B < rotatedWord (m) w.1 i).card : ℝ)
    let Q : (Fin n → ℕ) → Prop :=
      fun x => 32 * A ^ 2 < ∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2
    let smallSet : Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) :=
      {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1 ∧
        smallP w.1.1 w.1.2 (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2)}
    let largeSet : Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) := {w | largeL w}
    have hSmallCond : ∀ᵐ x ∂ν,
        uniformOn (univ : Set (Equiv.Perm (Fin n) × Fin n × Fin n))
          {q | smallP x q.1 q.2.1 q.2.2} ≤
          ENNReal.ofReal (144 * (B : ℝ) * (κ * r) / (lam * r) ^ 2) +
            2 * uniformOn (univ : Set (Equiv.Perm (Fin n))) {p | Ex x p} := by
      filter_upwards [hsum] with x hx
      have hx' : ∑ i, x i + 1 = n := by simpa only [Set.mem_ofPred_eq] using hx
      have hlpos : 0 < lam * r := mul_pos hlam hrpos
      have hBfrac : (B : ℝ) ≤ (lam * r) / 3 := hB_le_lam
      have h := measure_smallVarianceError_rotate_le (n := n) x hx' (fun p => m x p)
        (B := B) (K := κ * r) (l := lam * r) hlpos hBfrac
      simpa only [smallP, Ex] using h
    have hC_le : 144 * (B : ℝ) * (κ * r) / (lam * r) ^ 2 ≤ η / 4 := by
      have hCeq : 144 * (B : ℝ) * (κ * r) / (lam * r) ^ 2 =
          (144 * κ / lam ^ 2) * ((B : ℝ) / r) := by
        field_simp [hrpos.ne', hlam.ne']
      rw [hCeq]
      have hcoeff : 0 ≤ 144 * κ / lam ^ 2 := by positivity
      have h1 : (144 * κ / lam ^ 2) * ((B : ℝ) / r) ≤
          (144 * κ / lam ^ 2) * (2 * ε) :=
        mul_le_mul_of_nonneg_left hBdiv hcoeff
      have h2 : (144 * κ / lam ^ 2) * (2 * ε) ≤ η / 4 := by
        have hcoefpos : 0 < 1152 * κ / lam ^ 2 := by positivity
        have hm := mul_le_mul_of_nonneg_left (le_of_lt hε_eta) hcoefpos.le
        have hleft : (1152 * κ / lam ^ 2) * ((η / 4) * lam ^ 2 / (1152 * κ)) = η / 4 := by
          field_simp [hκpos.ne', hlam.ne']
        have hright : (144 * κ / lam ^ 2) * (2 * ε) = (288 * κ / lam ^ 2) * ε := by ring
        have hle : (288 * κ / lam ^ 2) * ε ≤ (1152 * κ / lam ^ 2) * ε := by
          gcongr
          norm_num
        rw [hleft] at hm
        rw [hright]
        exact le_trans hle hm
      exact le_trans h1 h2
    have hSmallBound : μ smallSet ≤ ENNReal.ofReal (η / 2) := by
      have hs := prod_volume_small_le hNpos (ν) smallP Ex
        (144 * (B : ℝ) * (κ * r) / (lam * r) ^ 2) hSmallCond
      have hEx_le : 2 * arrangedLaw (ν) {ω | Ex ω.1 ω.2} ≤ ENNReal.ofReal (η / 4) := by
        have hRec := arrangedLaw_recordExcess_gt_le_sup (ν) (r := r) (κ := κ)
          hrpos hκpos (hsum)
        have hRec' : arrangedLaw (ν) {ω | Ex ω.1 ω.2} ≤
            2 * arrangedLaw (ν) {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|} := by
          simpa [Ex] using hRec
        have hsupκ' : arrangedLaw (ν) {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|} ≤
            ENNReal.ofReal (η / 16) := hsupκj
        calc
          2 * arrangedLaw (ν) {ω | Ex ω.1 ω.2}
              ≤ 2 * (2 * arrangedLaw (ν)
                  {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|}) := by gcongr
          _ = 4 * arrangedLaw (ν) {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|} := by
                have h22 : (2 : ENNReal) * 2 = 4 := by norm_num
                calc
                  2 * (2 * arrangedLaw (ν)
                        {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|})
                      = (2 * 2) * arrangedLaw (ν)
                          {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|} :=
                        (mul_assoc _ _ _).symm
                  _ = 4 * arrangedLaw (ν)
                          {ω | ∃ u : I, κ / 2 < |arrangedPath (r) ω u|} := by rw [h22]
          _ ≤ 4 * ENNReal.ofReal (η / 16) := by gcongr
          _ = ENNReal.ofReal (η / 4) := by
                rw [show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num,
                  ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
                congr 1
                ring
      calc
        μ smallSet ≤ ENNReal.ofReal (144 * (B : ℝ) * (κ * r) / (lam * r) ^ 2) +
              2 * arrangedLaw (ν) {ω | Ex ω.1 ω.2} := by
              simpa only [μ, smallSet] using hs
        _ ≤ ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) := by gcongr
        _ = ENNReal.ofReal (η / 2) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              ring
    have hLQ : ∀ᵐ x ∂ν, ∀ p z, largeL ((x, p), z) → Q x := by
      filter_upwards [hsum] with x hx
      intro p z hz
      dsimp [largeL] at hz
      have hTle : ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊ ≤ n := floor_mul_le_n n (max z.1 z.2)
      have hM : lam * r < (((Finset.range ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊).filter
          fun i => B < rotatedWord (m) (x, p) i).card : ℝ) := hz.2.2
      have hMgap := card_large_mul_sq_le_energy (n := n) hrpos hε x
        (rotatePerm p (m x p)) hTle
      have hMgap' : lam * r * ε ^ 2 <
          ∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2 := by
        have heps2 : 0 < ε ^ 2 := by positivity
        have hMeps := mul_lt_mul_of_pos_right hM heps2
        have hq : (((Finset.range ⌊(n : ℝ) * (max z.1 z.2 : I)⌋₊).filter
              fun i => B < rotatedWord (m) (x, p) i).card : ℝ) * ε ^ 2 ≤
            ∑ i : Fin n, (((x i : ℝ) - 1) / r) ^ 2 := by
          have hq0 := hMgap
          rw [show ⌊ε * r + 1⌋₊ = B from hB.symm] at hq0
          dsimp only [rotatedWord]
          exact hq0
        exact lt_of_lt_of_le hMeps hq
      have hrge : 32 * A ^ 2 / (lam * ε ^ 2) ≤ r := hR4r
      have hlamε : 0 < lam * ε ^ 2 := by positivity
      have h32 : 32 * A ^ 2 ≤ lam * ε ^ 2 * r := by
        have hm := mul_le_mul_of_nonneg_left hrge hlamε.le
        have hcancel : (lam * ε ^ 2) * (32 * A ^ 2 / (lam * ε ^ 2)) = 32 * A ^ 2 := by
          field_simp [hlam.ne', hε.ne']
        rwa [hcancel] at hm
      have h32' : 32 * A ^ 2 ≤ lam * r * ε ^ 2 := by
        calc
          32 * A ^ 2 ≤ lam * ε ^ 2 * r := h32
          _ = lam * r * ε ^ 2 := by ring
      dsimp [Q]
      exact lt_of_le_of_lt h32' hMgap'
    have hLargeBound : μ largeSet ≤ ENNReal.ofReal (η / 2) := by
      have hQ := arrangedLaw_energy_cancel (ν) (c := c) (η := η) (r := r) (A := A)
        hcpos henergy hrpos hApos hr_mean (hsum) hsupEj
      have hQ' : arrangedLaw (ν) {ω | Q ω.1} ≤ ENNReal.ofReal (η / 2) := by
        simpa only [Q] using hQ
      calc
        μ largeSet = ((arrangedLaw (ν)).prod (volume : Measure (I × I))) {w | largeL w} := rfl
        _ ≤ arrangedLaw (ν) {ω | Q ω.1} := prod_volume_large_le (ν) Q largeL hLQ
        _ ≤ ENNReal.ofReal (η / 2) := hQ'
    let E0 : Set (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) :=
      {w | l < |wordCode n (r) (rotatedWord (m) w.1) 1 w.2 -
        pathCutoffCode ε (wordPath n (r) (rotatedWord (m) w.1)) 1 w.2|}
    have hE_sub_ae : {w : (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (I × I)) |
          w ∈ E0 ∧ (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}
        ≤ᵐ[μ] smallSet ∪ largeSet := by
      filter_upwards [hae_hsum] with w hw hwG
      have hwE0 : l < |wordCode n (r) (rotatedWord (m) w.1) 1 w.2 -
          pathCutoffCode ε (wordPath n (r) (rotatedWord (m) w.1)) 1 w.2| := hwG.1
      have hz1 : (w.2.1 : ℝ) < 1 := hwG.2.1
      have hz2 : (w.2.2 : ℝ) < 1 := hwG.2.2
      by_contra hnot
      have hnots : w ∉ smallSet := fun h => hnot (Or.inl h)
      have hnotl : w ∉ largeSet := fun h => hnot (Or.inr h)
      let k := rotatedWord (m) w.1
      let s := min w.2.1 w.2.2
      let t := max w.2.1 w.2.2
      let S := ⌊(n : ℝ) * (s : ℝ)⌋₊
      let T := ⌊(n : ℝ) * (t : ℝ)⌋₊
      have hst : s ≤ t := min_le_max
      have hTle : T ≤ n := by
        dsimp [T, t]
        exact floor_mul_le_n n (max w.2.1 w.2.2)
      have hdet := abs_wordLabelVar_sub_cutoffCode_le (n := n) hrpos k hst hε hTle
      have hword : wordCode n (r) k 1 w.2 = wordLabelVar k S T / r := by
        rw [wordCode_one]
      have hpath : pathCutoffCode ε (wordPath n (r) k) 1 w.2 =
          cutoffCode varCost (1 / 3) ε (wordPath n (r) k) s t := by
        rw [pathCutoffCode_one]
      have hE0' : l < |wordLabelVar k S T / r -
          cutoffCode varCost (1 / 3) ε (wordPath n (r) k) s t| := by
        rw [hword, hpath] at hwE0
        exact hwE0
      have hdet' : |wordLabelVar k S T / r -
          cutoffCode varCost (1 / 3) ε (wordPath n (r) k) s t| ≤
          (|smallVarianceError B k S T| +
            3 * (((Finset.range T).filter fun i => B < k i).card : ℝ)) / r := by
        simpa only [← hB, S, T, k, s, t] using hdet
      have hsmall_lt : |smallVarianceError B k
          (min (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n)
          (max (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n)| < lam * r := by
        have hns : ¬ smallP w.1.1 w.1.2 (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) := by
          intro hp
          exact hnots ⟨hz1, hz2, hp⟩
        have hns' : ¬ lam * r ≤ |smallVarianceError B
            (arrangedWord w.1.1 (rotatePerm w.1.2 (m w.1.1 w.1.2)))
            (min (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n)
            (max (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n)| := by
          simpa only [smallP] using hns
        exact lt_of_not_ge hns'
      have hlarge_le : (((Finset.range T).filter fun i => B < k i).card : ℝ) ≤ lam * r := by
        have hnl : ¬ largeL w := fun h => hnotl h
        have hnl' : ¬ lam * r < (((Finset.range ⌊(n : ℝ) * (max w.2.1 w.2.2 : I)⌋₊).filter
            fun i => B < rotatedWord (m) w.1 i).card : ℝ) := by
          intro h
          exact hnl ⟨hz1, hz2, h⟩
        simpa only [T, t, k] using le_of_not_gt hnl'
      have hSfin : S = ((min (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n) : ℕ) := by
        simpa only [S, s] using floor_mul_min_fin (n := n) hNpos (z := w.2) ⟨hz1, hz2⟩
      have hTfin : T = ((max (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n) : ℕ) := by
        simpa only [T, t] using floor_mul_max_fin (n := n) hNpos (z := w.2) ⟨hz1, hz2⟩
      have hsmall_eq : smallVarianceError B k S T =
          smallVarianceError B (arrangedWord w.1.1 (rotatePerm w.1.2 (m w.1.1 w.1.2)))
            (min (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n)
            (max (floorFin n hNpos w.2.1) (floorFin n hNpos w.2.2) : Fin n) := by
        rw [hSfin, hTfin]
        rfl
      have hsmall_lt' : |smallVarianceError B k S T| < lam * r := by
        rw [hsmall_eq]
        exact hsmall_lt
      have hmul := mul_le_mul_of_nonneg_right hdet' hrpos.le
      have hcancel : ((|smallVarianceError B k S T| +
            3 * (((Finset.range T).filter fun i => B < k i).card : ℝ)) / r) * r =
          |smallVarianceError B k S T| +
            3 * (((Finset.range T).filter fun i => B < k i).card : ℝ) :=
        div_mul_cancel₀ _ hrpos.ne'
      rw [hcancel] at hmul
      have h4lam : 4 * lam = l := by rw [hlam_eq]; ring
      have hltnum : |smallVarianceError B k S T| +
            3 * (((Finset.range T).filter fun i => B < k i).card : ℝ) < l * r := by
        nlinarith
      have hltprod : |wordLabelVar k S T / r -
            cutoffCode varCost (1 / 3) ε (wordPath n (r) k) s t| * r < l * r :=
        lt_of_le_of_lt hmul hltnum
      have hlt : |wordLabelVar k S T / r -
            cutoffCode varCost (1 / 3) ε (wordPath n (r) k) s t| < l :=
        lt_of_mul_lt_mul_right hltprod hrpos.le
      exact lt_asymm hE0' hlt
    have hE0_boundary : μ E0 ≤ μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) := by
      have hsub : E0 ⊆ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) ∪
          {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)} := by
        intro w hw
        by_cases hg : (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1
        · exact Or.inl ⟨hw, hg⟩
        · exact Or.inr hg
      have hzero : μ {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)} = 0 := by
        simpa only [μ] using prod_volume_boundary_zero (ν)
      calc
        μ E0 ≤ μ ((E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) ∪
            {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)}) := measure_mono hsub
        _ ≤ μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) +
              μ {w | ¬ ((w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1)} := measure_union_le _ _
        _ = μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) := by rw [hzero, add_zero]
    have hE0_small : μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) ≤
        μ smallSet + μ largeSet := by
      calc
        μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1})
            ≤ μ (smallSet ∪ largeSet) := measure_mono_ae hE_sub_ae
        _ ≤ μ smallSet + μ largeSet := measure_union_le _ _
    calc
      μ {w | l < |wordCode n (r) (rotatedWord (m) w.1) 1 w.2 -
          pathCutoffCode ε (wordPath n (r) (rotatedWord (m) w.1)) 1 w.2|}
          = μ E0 := rfl
      _ ≤ μ (E0 ∩ {w | (w.2.1 : ℝ) < 1 ∧ (w.2.2 : ℝ) < 1}) := hE0_boundary
      _ ≤ μ smallSet + μ largeSet := hE0_small
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
            add_le_add hSmallBound hLargeBound
      _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring


/-- Auxiliary form of `exists_eventually_measure_wordCode_sub_le`, in which the condition on the degrees is
required only for the distance code. -/
private theorem exists_eventually_measure_wordCode_sub_le_aux (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) (b : Fin 2)
    (hdeg : b = 0 → ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      ∀ j, ∀ᵐ x ∂ν j, ∀ i, x i ≤ 1 ∨ d j ≤ x i)
    {l η : ℝ} (hl : 0 < l) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ j in atTop, (arrangedLaw (ν j)).prod (volume : Measure (I × I))
      {w | l < |wordCode (N j) (r j) (rotatedWord (m j) w.1) b w.2 -
        pathCutoffCode ε (wordPath (N j) (r j) (rotatedWord (m j) w.1)) b w.2|} ≤ ENNReal.ofReal η := by
  classical
  let d : ℕ → ℕ :=
    if hb : b = 0 then (hdeg hb).choose else fun j => j + 1
  have hd : Tendsto d atTop atTop := by
    by_cases hb : b = 0
    · simpa [d, hb] using (hdeg hb).choose_spec.1
    · have hdeq : d = fun j => j + 1 := by
        funext j
        simp [d, hb]
      rw [hdeq]
      exact tendsto_atTop_mono (fun j => Nat.le_succ j) tendsto_id
  obtain ⟨c, hcpos, henergy⟩ := exists_le_measure_permutedPath_energy
  set lam : ℝ := l / 4
  have hlam : 0 < lam := by positivity
  obtain ⟨Aκ0, hAκ0⟩ := hbdd (η / 16) (by positivity)
  set κ : ℝ := max (2 * Aκ0) 2
  have hκpos : 0 < κ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hκA : Aκ0 ≤ κ / 2 := by
    have := le_max_left (2 * Aκ0) 2
    linarith
  have hsupκ : ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | ∃ u : I, κ / 2 < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal (η / 16) := by
    filter_upwards [hAκ0] with j hj
    refine le_trans ?_ hj
    apply measure_mono
    rintro ω ⟨u, hu⟩
    exact ⟨u, lt_of_le_of_lt hκA hu⟩
  obtain ⟨AE0, hAE0⟩ := hbdd (c * η / 2) (by positivity)
  set A : ℝ := max AE0 1
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hAEle : AE0 ≤ A := le_max_left _ _
  have hsupE : ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal (c * η / 2) := by
    filter_upwards [hAE0] with j hj
    refine le_trans ?_ hj
    apply measure_mono
    rintro ω ⟨u, hu⟩
    exact ⟨u, lt_of_le_of_lt hAEle hu⟩
  set ε₀ : ℝ := min (lam / 12) ((η / 4) * lam ^ 2 / (1152 * κ))
  have hε₀pos : 0 < ε₀ := by
    apply lt_min
    · positivity
    · positivity
  refine ⟨ε₀, hε₀pos, ?_⟩
  intro ε hε hεlt
  have hε_lam : ε < lam / 12 := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε_eta : ε < (η / 4) * lam ^ 2 / (1152 * κ) :=
    lt_of_lt_of_le hεlt (min_le_right _ _)
  let Rmin : ℝ := max (1 / (2 * A)) (max (1 / ε) (max (6 / lam) (32 * A ^ 2 / (lam * ε ^ 2))))
  have hR1 : 1 / (2 * A) ≤ Rmin := le_max_left _ _
  have hR2 : 1 / ε ≤ Rmin := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR3 : 6 / lam ≤ Rmin :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hR4 : 32 * A ^ 2 / (lam * ε ^ 2) ≤ Rmin :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  let Dmin : ℕ := Nat.ceil (κ / lam) + 2
  filter_upwards [hd.eventually (eventually_ge_atTop Dmin),
    hr.eventually (eventually_ge_atTop Rmin), hsupκ, hsupE]
    with j hDge hRj hsupκj hsupEj
  have hrpos : 0 < r j := by
    have heps : 0 < 1 / ε := by positivity
    have hle : 1 / ε ≤ r j := le_trans hR2 hRj
    linarith
  have hr_mean : 1 / (2 * r j) ≤ A := by
    have h2A : 0 < 2 * A := by positivity
    have hle : 1 / (2 * A) ≤ r j := le_trans hR1 hRj
    have hprod : 1 ≤ (2 * A) * r j := by
      have hm := mul_le_mul_of_nonneg_left hle h2A.le
      have hcancel : (2 * A) * (1 / (2 * A)) = 1 := by field_simp [hApos.ne']
      rwa [hcancel] at hm
    rw [div_le_iff₀ (by positivity : 0 < 2 * r j)]
    nlinarith
  have hr_inv_le : 1 / r j ≤ ε := by
    have hle : 1 / ε ≤ r j := le_trans hR2 hRj
    have h := one_div_le_one_div_of_le (by positivity : 0 < 1 / ε) hle
    simpa [one_div_one_div] using h
  have hBdiv : (⌊ε * r j + 1⌋₊ : ℝ) / r j ≤ 2 * ε := by
    have hfloor := Nat.floor_le (by positivity : (0 : ℝ) ≤ ε * r j + 1)
    have h1 : 1 ≤ ε * r j := by
      have hm := mul_le_mul_of_nonneg_right hr_inv_le hrpos.le
      have hcancel : (1 / r j) * r j = 1 := one_div_mul_cancel hrpos.ne'
      rwa [hcancel] at hm
    rw [div_le_iff₀ hrpos]
    nlinarith
  have hB_le_lam : (⌊ε * r j + 1⌋₊ : ℝ) ≤ lam * r j / 3 := by
    have hfloor := Nat.floor_le (by positivity : (0 : ℝ) ≤ ε * r j + 1)
    have hεr : ε * r j ≤ lam * r j / 12 := by
      have := mul_le_mul_of_nonneg_right hε_lam.le hrpos.le
      nlinarith
    have h1 : 1 ≤ lam * r j / 6 := by
      have hle : 6 / lam ≤ r j := le_trans hR3 hRj
      have hm := mul_le_mul_of_nonneg_left hle hlam.le
      have hcancel : lam * (6 / lam) = 6 := by field_simp [hlam.ne']
      have hm' : 6 ≤ lam * r j := by simpa [hcancel] using hm
      linarith
    nlinarith
  let n := N j
  let B : ℕ := ⌊ε * r j + 1⌋₊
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
  have hDge' : Nat.ceil (κ / lam) + 2 ≤ d j := by simpa only [Dmin] using hDge
  have hD2 : 2 ≤ d j := by omega
  have hdcast : ((d j - 1 : ℕ) : ℝ) = (d j : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ d j by omega)]
    norm_num
  have hDpos : (0 : ℝ) < (d j : ℝ) - 1 := by
    have hnat : (0 : ℝ) < ((d j - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < d j - 1 by omega)
    linarith
  have hDminus : κ / lam ≤ (d j : ℝ) - 1 := by
    have hceil : κ / lam ≤ (Nat.ceil (κ / lam) : ℝ) := Nat.le_ceil _
    have hcast : (Nat.ceil (κ / lam) : ℝ) ≤ ((d j - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show Nat.ceil (κ / lam) ≤ d j - 1 by omega)
    linarith
  have hbias : κ * r j / (2 * ((d j : ℝ) - 1)) ≤ lam * r j / 2 := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hDpos)]
    have hle : κ ≤ lam * ((d j : ℝ) - 1) := by
      have hm := mul_le_mul_of_nonneg_left hDminus hlam.le
      have hcancel : lam * (κ / lam) = κ := by field_simp [hlam.ne']
      rwa [hcancel] at hm
    have hm := mul_le_mul_of_nonneg_right hle hrpos.le
    nlinarith
  have hl_ge : lam * r j / 2 ≤ lam * r j - κ * r j / (2 * ((d j : ℝ) - 1)) := by
    linarith
  by_cases hb : b = 0
  · have hdeg_d : ∀ᵐ x ∂ν j, ∀ i, x i ≤ 1 ∨ d j ≤ x i := by
      have hd_eq : d = (hdeg hb).choose := by
        simpa only [d] using dite_eq_left hb
      rw [hd_eq]
      exact (hdeg hb).choose_spec.2 j
    subst b
    exact rotated_dist_aux (n := n) hNpos (ν j) (r := r j) hrpos (hsum j)
      (d := d j) hD2 hdeg_d (m := fun x p => m j x p)
      (l := l) (η := η) (lam := lam) (c := c) (A := A) (κ := κ) (ε := ε)
      hl hη hlam (by dsimp [lam]) hcpos hκpos hApos henergy hr_mean hsupκj hsupEj
      (B := B) (by dsimp [B]) (by simpa only [B] using hBdiv) hε hε_lam hε_eta
      (le_trans hR4 hRj) hl_ge
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst b
    exact rotated_var_aux (n := n) hNpos (ν j) (r := r j) hrpos (hsum j)
      (m := fun x p => m j x p)
      (l := l) (η := η) (lam := lam) (c := c) (A := A) (κ := κ) (ε := ε)
      hl hη hlam (by dsimp [lam]) hcpos hκpos hApos henergy hr_mean hsupκj hsupEj
      (B := B) (by dsimp [B]) (by simpa only [B] using hB_le_lam) (by simpa only [B] using hBdiv)
      hε hε_eta (le_trans hR4 hRj)

/-- Random rows of degrees with sum one less than their number, whose degrees larger than `1` tend
uniformly to infinity, are arranged uniformly and then read from an arbitrary position, which may depend on
the arrangement. If the rescaled paths before the rotation are bounded in probability, the codes of the
rotated word at two independent uniform times are close in probability to those of its path with a small
cutoff. -/
theorem exists_eventually_measure_wordCode_sub_le (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hdeg : ∀ j, ∀ᵐ x ∂ν j, ∀ i, x i ≤ 1 ∨ d j ≤ x i)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) (b : Fin 2) {l η : ℝ} (hl : 0 < l) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ j in atTop, (arrangedLaw (ν j)).prod (volume : Measure (I × I))
      {w | l < |wordCode (N j) (r j) (rotatedWord (m j) w.1) b w.2 -
        pathCutoffCode ε (wordPath (N j) (r j) (rotatedWord (m j) w.1)) b w.2|} ≤ ENNReal.ofReal η := by
  exact exists_eventually_measure_wordCode_sub_le_aux hr hsum hbdd m b
    (fun _ => ⟨d, hd, hdeg⟩) hl hη

/-- The variance code needs no condition on the degrees: for the code with index `1`, the conclusion of
`exists_eventually_measure_wordCode_sub_le` holds without a lower bound on the large degrees. -/
theorem exists_eventually_measure_wordCode_one_sub_le (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {l η : ℝ} (hl : 0 < l) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε < ε₀ → ∀ᶠ j in atTop, (arrangedLaw (ν j)).prod (volume : Measure (I × I))
      {w | l < |wordCode (N j) (r j) (rotatedWord (m j) w.1) 1 w.2 -
        pathCutoffCode ε (wordPath (N j) (r j) (rotatedWord (m j) w.1)) 1 w.2|} ≤ ENNReal.ofReal η := by
  exact exists_eventually_measure_wordCode_sub_le_aux hr hsum hbdd m 1
    (fun h => absurd h (by decide)) hl hη

end LevyMaps
