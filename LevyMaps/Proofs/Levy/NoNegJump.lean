module

public import LevyMaps.Proofs.Theorem62.BridgeLaw
public import LevyMaps.Proofs.Theorem11.Excursion
public import LevyMaps.Proofs.Levy.Laplace
public import LevyMaps.Proofs.Levy.Occupation
public import BGW.Skorokhod.JumpEnumeration

/-!
# Absence of negative jumps

The process, its bridges and its excursion have almost surely no negative jump.
-/

@[expose] public section

namespace LevyMaps

open MeasureTheory BGW.Skorokhod
open scoped NNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}


private lemma noNegJump_iff_cover (f : D 1 ℝ) :
    NoNegJump f ↔ ∀ n : ℕ,
      Function.leftLim f (unitJumpTimeCover n f) ≤ f (unitJumpTimeCover n f) := by
  constructor
  · intro hf n
    exact hf (unitJumpTimeCover n f)
  · intro h t
    by_contra hlt
    have hgt : f t < Function.leftLim f t := lt_of_not_ge hlt
    have hne : f t ≠ Function.leftLim f t := ne_of_lt hgt
    obtain ⟨n, hn⟩ := unitJumpTimeCover_spec.2 f t hne
    have hn' := h n
    rw [hn] at hn'
    exact hlt hn'


/-- The set of paths without negative jumps is measurable. -/
theorem measurableSet_noNegJump : MeasurableSet {f : D 1 ℝ | NoNegJump f} := by
  have hset : {f : D 1 ℝ | NoNegJump f} =
      ⋂ n : ℕ, {f : D 1 ℝ |
        Function.leftLim f (unitJumpTimeCover n f) ≤ f (unitJumpTimeCover n f)} := by
    ext f
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact noNegJump_iff_cover f
  rw [hset]
  apply MeasurableSet.iInter
  intro n
  have hσ : Measurable (unitJumpTimeCover n) := unitJumpTimeCover_spec.1 n
  have hpair : Measurable (fun f : D 1 ℝ => (f, unitJumpTimeCover n f)) :=
    measurable_id.prodMk hσ
  have hleft : Measurable (fun f : D 1 ℝ =>
      Function.leftLim f (unitJumpTimeCover n f)) :=
    measurable_unitLeftLim.comp hpair
  have hval : Measurable (fun f : D 1 ℝ => f (unitJumpTimeCover n f)) :=
    BGW.Skorokhod.measurable_eval₂.comp hpair
  exact measurableSet_le hleft hval



private def NoNegJumpAt (a : ℝ) (f : D a ℝ) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) a, Function.leftLim f t ≤ f t

private lemma leftLim_restrict_DLoc (T : ℝ≥0) (f : DLoc)
    (t : Set.Icc (0 : ℝ) (T : ℝ)) :
    Function.leftLim (DLoc.restrict T f) t =
      Function.leftLim f.1 ⟨(t : ℝ), t.2.1⟩ := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    have hbot' : IsBot (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2
    have hL : Function.leftLim (DLoc.restrict T f) t = DLoc.restrict T f t :=
      leftLim_eq_of_isBot hbot
    have hR : Function.leftLim f.1 ⟨(t : ℝ), t.2.1⟩ =
        f.1 ⟨(t : ℝ), t.2.1⟩ :=
      leftLim_eq_of_isBot hbot'
    have hV : DLoc.restrict T f t = f.1 ⟨(t : ℝ), t.2.1⟩ := rfl
    rw [hL, hR, hV]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have hne : Filter.NeBot (nhdsWithin t (Set.Iio t)) :=
      nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) (T : ℝ))
        ⟨⟨0, le_rfl, T.2⟩, htpos⟩
    let inc : Set.Icc (0 : ℝ) (T : ℝ) → ℝ≥0 := fun u => ⟨(u : ℝ), u.2.1⟩
    have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
    have hmap : Filter.Tendsto inc (nhdsWithin t (Set.Iio t))
        (nhdsWithin (inc t) (Set.Iio (inc t))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (hinc.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact hu
    have h1 : Filter.Tendsto (DLoc.restrict T f) (nhdsWithin t (Set.Iio t))
        (nhds (Function.leftLim (DLoc.restrict T f) t)) :=
      (isCadlag (DLoc.restrict T f)).tendsto_nhdsLT_leftLim t
    have h2 : Filter.Tendsto (fun u => f.1 (inc u)) (nhdsWithin t (Set.Iio t))
        (nhds (Function.leftLim f.1 (inc t))) :=
      f.2.tendsto_nhdsLT_leftLim (inc t) |>.comp hmap
    have hsame : (fun u : Set.Icc (0 : ℝ) (T : ℝ) => DLoc.restrict T f u) =
        fun u => f.1 (inc u) := rfl
    have heh : (fun u : Set.Icc (0 : ℝ) (T : ℝ) => DLoc.restrict T f u)
        =ᶠ[nhdsWithin t (Set.Iio t)] fun u => f.1 (inc u) :=
      Filter.Eventually.of_forall (fun x => congrFun hsame x)
    exact tendsto_nhds_unique' hne (h1.congr' heh) h2

private noncomputable def restrictUnit (f : DLoc) : D 1 ℝ :=
  DLoc.restrict 1 f

private lemma leftLim_restrictUnit (f : DLoc) (t : unitInterval) :
    Function.leftLim (restrictUnit f) t = Function.leftLim f.1 ⟨(t : ℝ), t.2.1⟩ := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    have hbot' : IsBot (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2
    have hL : Function.leftLim (restrictUnit f) t = restrictUnit f t :=
      leftLim_eq_of_isBot hbot
    have hR : Function.leftLim f.1 ⟨(t : ℝ), t.2.1⟩ =
        f.1 ⟨(t : ℝ), t.2.1⟩ :=
      leftLim_eq_of_isBot hbot'
    have hV : restrictUnit f t = f.1 ⟨(t : ℝ), t.2.1⟩ := rfl
    rw [hL, hR, hV]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have hne : Filter.NeBot (nhdsWithin t (Set.Iio t)) :=
      nhdsLT_neBot_of_exists_lt (α := unitInterval)
        ⟨⟨0, le_rfl, zero_le_one⟩, htpos⟩
    let inc : unitInterval → ℝ≥0 := fun u => ⟨(u : ℝ), u.2.1⟩
    have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
    have hmap : Filter.Tendsto inc (nhdsWithin t (Set.Iio t))
        (nhdsWithin (inc t) (Set.Iio (inc t))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (hinc.tendsto t).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact hu
    have h1 : Filter.Tendsto (restrictUnit f) (nhdsWithin t (Set.Iio t))
        (nhds (Function.leftLim (restrictUnit f) t)) :=
      (isCadlag (restrictUnit f)).tendsto_nhdsLT_leftLim t
    have h2 : Filter.Tendsto (fun u => f.1 (inc u)) (nhdsWithin t (Set.Iio t))
        (nhds (Function.leftLim f.1 (inc t))) :=
      f.2.tendsto_nhdsLT_leftLim (inc t) |>.comp hmap
    have hsame : (fun u : unitInterval => restrictUnit f u) =
        fun u => f.1 (inc u) := rfl
    have heh : (fun u : unitInterval => restrictUnit f u)
        =ᶠ[nhdsWithin t (Set.Iio t)] fun u => f.1 (inc u) :=
      Filter.Eventually.of_forall (fun x => congrFun hsame x)
    exact tendsto_nhds_unique' hne (h1.congr' heh) h2

private lemma noNegJump_restrict_one_of_forall (f : DLoc)
    (h : ∀ t : ℝ≥0, Function.leftLim f.1 t ≤ f.1 t) :
    NoNegJump (restrictUnit f) := by
  intro t
  rw [leftLim_restrictUnit f t]
  exact h ⟨(t : ℝ), t.2.1⟩

private lemma extendToDLoc_leftLim_aux {T : ℝ≥0} (g : D (T : ℝ) ℝ) {t : ℝ≥0}
    (ht0 : 0 < t) (htT : t ≤ T) :
    Function.leftLim (BGW.Skorokhod.extendToDLoc T g).1 t =
      Function.leftLim g ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast htT⟩ := by
  have hne : Filter.NeBot (nhdsWithin t (Set.Iio t)) :=
    nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, ht0⟩
  let κ : ℝ≥0 → Set.Icc (0 : ℝ) (T : ℝ) := fun u =>
    ⟨min (u : ℝ) T, le_min u.2 T.2, min_le_right _ _⟩
  have hκc : Continuous κ :=
    Continuous.subtype_mk (continuous_subtype_val.min continuous_const) _
  have hκt : κ t = ⟨(t : ℝ), NNReal.coe_nonneg t, by exact_mod_cast htT⟩ := by
    apply Subtype.ext
    change min (t : ℝ) (T : ℝ) = (t : ℝ)
    exact min_eq_left (by exact_mod_cast htT)
  have hmap : Filter.Tendsto κ (nhdsWithin t (Set.Iio t))
      (nhdsWithin (κ t) (Set.Iio (κ t))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa [hκt] using (hκc.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change (u : ℝ) < (t : ℝ) at hu
      apply Subtype.coe_lt_coe.mp
      change min (u : ℝ) (T : ℝ) < min (t : ℝ) (T : ℝ)
      have huT : (u : ℝ) ≤ (T : ℝ) := hu.le.trans (by exact_mod_cast htT)
      rw [min_eq_left huT, min_eq_left (by exact_mod_cast htT)]
      exact hu
  have h1 : Filter.Tendsto (BGW.Skorokhod.extendToDLoc T g).1 (nhdsWithin t (Set.Iio t))
      (nhds (Function.leftLim (BGW.Skorokhod.extendToDLoc T g).1 t)) :=
    (BGW.Skorokhod.extendToDLoc T g).2.tendsto_nhdsLT_leftLim t
  have h2 : Filter.Tendsto (fun u => g (κ u)) (nhdsWithin t (Set.Iio t))
      (nhds (Function.leftLim g (κ t))) :=
    (isCadlag g).tendsto_nhdsLT_leftLim (κ t) |>.comp hmap
  have hsame : (fun u : ℝ≥0 => (BGW.Skorokhod.extendToDLoc T g).1 u) =
      fun u => g (κ u) := rfl
  have heh : (fun u : ℝ≥0 => (BGW.Skorokhod.extendToDLoc T g).1 u)
      =ᶠ[nhdsWithin t (Set.Iio t)] fun u => g (κ u) :=
    Filter.Eventually.of_forall (fun x => congrFun hsame x)
  have hres := tendsto_nhds_unique' hne (h1.congr' heh) h2
  simpa [hκt] using hres

private lemma leftLim_extendToDLoc_gt {a : ℝ≥0} (g : D (a : ℝ) ℝ) {t : ℝ≥0}
    (ht : a < t) :
    Function.leftLim (BGW.Skorokhod.extendToDLoc a g).1 t =
      g ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩ := by
  have hne : Filter.NeBot (nhdsWithin t (Set.Iio t)) :=
    nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨a, ht⟩
  apply leftLim_eq_of_tendsto (f := (BGW.Skorokhod.extendToDLoc a g).1) (h := hne)
  have hev : (BGW.Skorokhod.extendToDLoc a g).1 =ᶠ[nhdsWithin t (Set.Iio t)]
      fun _ => g ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩ := by
    filter_upwards [(eventually_gt_nhds ht).filter_mono nhdsWithin_le_nhds] with s hs
    change g ⟨min (s : ℝ) (a : ℝ), le_min s.2 a.coe_nonneg,
      min_le_right _ _⟩ = g ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩
    congr 1
    exact Subtype.ext (min_eq_right hs.le)
  exact (Filter.tendsto_congr' hev).mpr tendsto_const_nhds

private noncomputable def extendToUnit (a : ℝ≥0) (g : D (a : ℝ) ℝ) : D 1 ℝ :=
  restrictUnit (BGW.Skorokhod.extendToDLoc a g)

private lemma eval_extend_restrict_one_le {a : ℝ≥0} (g : D (a : ℝ) ℝ)
    {t : unitInterval} (ht : (t : ℝ) ≤ (a : ℝ)) :
    extendToUnit a g t = g ⟨(t : ℝ), t.2.1, ht⟩ := by
  change g ⟨min (t : ℝ) (a : ℝ), le_min t.2.1 a.coe_nonneg,
    min_le_right _ _⟩ = g ⟨(t : ℝ), t.2.1, ht⟩
  congr 1
  exact Subtype.ext (min_eq_left ht)

private lemma eval_extend_restrict_one_gt {a : ℝ≥0} (g : D (a : ℝ) ℝ)
    {t : unitInterval} (ht : (a : ℝ) < (t : ℝ)) :
    extendToUnit a g t = g ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩ := by
  change g ⟨min (t : ℝ) (a : ℝ), le_min t.2.1 a.coe_nonneg,
    min_le_right _ _⟩ = g ⟨(a : ℝ), a.coe_nonneg, le_rfl⟩
  congr 1
  exact Subtype.ext (min_eq_right ht.le)

private lemma leftLim_extend_restrict_one_le {a : ℝ≥0} (g : D (a : ℝ) ℝ)
    {t : unitInterval} (ht : (t : ℝ) ≤ (a : ℝ)) :
    Function.leftLim (extendToUnit a g) t =
      Function.leftLim g ⟨(t : ℝ), t.2.1, ht⟩ := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbotE : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    have hbotG : IsBot (⟨(t : ℝ), t.2.1, ht⟩ : Set.Icc (0 : ℝ) (a : ℝ)) := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    rw [leftLim_eq_of_isBot hbotE, leftLim_eq_of_isBot hbotG,
      eval_extend_restrict_one_le g ht]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have htposNN : (0 : ℝ≥0) < (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) := htpos
    have hta : (⟨(t : ℝ), t.2.1⟩ : ℝ≥0) ≤ a := by exact_mod_cast ht
    have h1 : Function.leftLim (extendToUnit a g) t =
        Function.leftLim (BGW.Skorokhod.extendToDLoc a g).1 ⟨(t : ℝ), t.2.1⟩ := by
      simpa [extendToUnit] using leftLim_restrictUnit (BGW.Skorokhod.extendToDLoc a g) t
    rw [h1, extendToDLoc_leftLim_aux g htposNN hta]
    congr 1

private lemma leftLim_extend_restrict_one_gt {a : ℝ≥0} (g : D (a : ℝ) ℝ)
    {t : unitInterval} (ht : (a : ℝ) < (t : ℝ)) :
    Function.leftLim (extendToUnit a g) t = extendToUnit a g t := by
  have h1 : Function.leftLim (extendToUnit a g) t =
      Function.leftLim (BGW.Skorokhod.extendToDLoc a g).1 ⟨(t : ℝ), t.2.1⟩ := by
    simpa [extendToUnit] using leftLim_restrictUnit (BGW.Skorokhod.extendToDLoc a g) t
  rw [h1, leftLim_extendToDLoc_gt g (t := ⟨(t : ℝ), t.2.1⟩) (by exact_mod_cast ht)]
  exact (eval_extend_restrict_one_gt g ht).symm

private lemma noNegJumpAt_iff_restrict_extend {a : ℝ≥0} (ha : (a : ℝ) ≤ 1)
    (g : D (a : ℝ) ℝ) :
    NoNegJumpAt (a : ℝ) g ↔ NoNegJump (extendToUnit a g) := by
  constructor
  · intro hg t
    by_cases hle : (t : ℝ) ≤ (a : ℝ)
    · rw [leftLim_extend_restrict_one_le g hle, eval_extend_restrict_one_le g hle]
      exact hg ⟨(t : ℝ), t.2.1, hle⟩
    · rw [leftLim_extend_restrict_one_gt g (lt_of_not_ge hle)]
  · intro hE t
    let tI : unitInterval := ⟨(t : ℝ), t.2.1, le_trans t.2.2 ha⟩
    have hle : (tI : ℝ) ≤ (a : ℝ) := t.2.2
    have ht := hE tI
    rw [leftLim_extend_restrict_one_le g hle, eval_extend_restrict_one_le g hle] at ht
    simpa [tI] using ht

private lemma measurable_restrictUnit : Measurable restrictUnit :=
  DLoc.measurable_restrict 1

private lemma measurable_extendToUnit (a : ℝ≥0) : Measurable (extendToUnit a) :=
  measurable_restrictUnit.comp (BGW.Skorokhod.measurable_extendToDLoc a)

private lemma measurableSet_noNegJumpAt {a : ℝ≥0} (ha : (a : ℝ) ≤ 1) :
    MeasurableSet {g : D (a : ℝ) ℝ | NoNegJumpAt (a : ℝ) g} := by
  have hmap : Measurable (extendToUnit a) := measurable_extendToUnit a
  have hset : {g : D (a : ℝ) ℝ | NoNegJumpAt (a : ℝ) g} =
      (extendToUnit a) ⁻¹' {f : D 1 ℝ | NoNegJump f} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    exact noNegJumpAt_iff_restrict_extend ha g
  rw [hset]
  exact hmap measurableSet_noNegJump

private lemma noNegJumpAt_restrict_of_forall (f : DLoc) (a : ℝ≥0)
    (h : ∀ t : ℝ≥0, Function.leftLim f.1 t ≤ f.1 t) :
    NoNegJumpAt (a : ℝ) (DLoc.restrict a f) := by
  intro t
  rw [leftLim_restrict_DLoc a f t]
  exact h ⟨(t : ℝ), t.2.1⟩

private lemma leftLim_restrict_compact_sub {T a : ℝ} (haT : a ≤ T) (g : D T ℝ)
    {t : Set.Icc (0 : ℝ) a} (ht : 0 < (t : ℝ)) :
    Function.leftLim (BGW.Skorokhod.restrict haT g) t =
      Function.leftLim g ⟨(t : ℝ), t.2.1, by linarith [t.2.2]⟩ := by
  have ha0 : 0 ≤ a := t.2.1.trans t.2.2
  have hne : Filter.NeBot (nhdsWithin t (Set.Iio t)) :=
    nhdsLT_neBot_of_exists_lt (α := Set.Icc (0 : ℝ) a)
      ⟨⟨0, le_rfl, ha0⟩, ht⟩
  let inc : Set.Icc (0 : ℝ) a → Set.Icc (0 : ℝ) T := fun s =>
    ⟨(s : ℝ), s.2.1, by linarith [s.2.2]⟩
  have hinc : Continuous inc := Continuous.subtype_mk continuous_subtype_val _
  have hmap : Filter.Tendsto inc (nhdsWithin t (Set.Iio t))
      (nhdsWithin (inc t) (Set.Iio (inc t))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (hinc.tendsto t).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hs
  have h1 : Filter.Tendsto (BGW.Skorokhod.restrict haT g) (nhdsWithin t (Set.Iio t))
      (nhds (Function.leftLim (BGW.Skorokhod.restrict haT g) t)) :=
    (isCadlag (BGW.Skorokhod.restrict haT g)).tendsto_nhdsLT_leftLim t
  have h2 : Filter.Tendsto (fun s => g (inc s)) (nhdsWithin t (Set.Iio t))
      (nhds (Function.leftLim g (inc t))) :=
    (isCadlag g).tendsto_nhdsLT_leftLim (inc t) |>.comp hmap
  have hsame : (fun s : Set.Icc (0 : ℝ) a => BGW.Skorokhod.restrict haT g s) =
      fun s => g (inc s) := rfl
  have heh : (fun s : Set.Icc (0 : ℝ) a => BGW.Skorokhod.restrict haT g s)
      =ᶠ[nhdsWithin t (Set.Iio t)] fun s => g (inc s) :=
    Filter.Eventually.of_forall (fun x => congrFun hsame x)
  exact tendsto_nhds_unique' hne (h1.congr' heh) h2

private lemma leftLim_restrict_compact_all {T a : ℝ} (haT : a ≤ T) (g : D T ℝ)
    (t : Set.Icc (0 : ℝ) a) :
    Function.leftLim (BGW.Skorokhod.restrict haT g) t =
      Function.leftLim g ⟨(t : ℝ), t.2.1, by linarith [t.2.2]⟩ := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    have hbot' : IsBot (⟨(t : ℝ), t.2.1, by linarith [t.2.2]⟩ : Set.Icc (0 : ℝ) T) := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    rw [leftLim_eq_of_isBot hbot, leftLim_eq_of_isBot hbot']
    rfl
  · exact leftLim_restrict_compact_sub haT g (lt_of_le_of_ne t.2.1 (Ne.symm ht0))

private lemma leftLim_le_of_noNegJumpAt_restrict {a T : ℝ} (haT : a ≤ T) (f : D T ℝ)
    (h : NoNegJumpAt a (BGW.Skorokhod.restrict haT f))
    {u : Set.Icc (0 : ℝ) T} (hu : (u : ℝ) ≤ a) :
    Function.leftLim f u ≤ f u := by
  let t : Set.Icc (0 : ℝ) a := ⟨(u : ℝ), u.2.1, hu⟩
  have h' := h t
  rw [leftLim_restrict_compact_all haT f t] at h'
  have hu' : (⟨(t : ℝ), t.2.1, by linarith [t.2.2]⟩ : Set.Icc (0 : ℝ) T) = u :=
    Subtype.ext rfl
  have hval : BGW.Skorokhod.restrict haT f t = f u := rfl
  rw [hu', hval] at h'
  exact h'

private noncomputable def unitPrefix (n : ℕ) : ℝ≥0 :=
  NNReal.mk (1 - 1 / (n + 2 : ℝ)) (by
    have hpos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have hge : (1 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (show 1 ≤ n + 2 by omega)
    have hinv : 1 / (n + 2 : ℝ) ≤ 1 := by
      rw [div_le_one hpos]
      exact hge
    linarith)

private lemma unitPrefix_coe (n : ℕ) :
    (unitPrefix n : ℝ) = 1 - 1 / (n + 2 : ℝ) := rfl

private lemma unitPrefix_pos (n : ℕ) : 0 < unitPrefix n := by
  apply NNReal.coe_pos.mp
  rw [unitPrefix_coe]
  have hge : (2 : ℝ) ≤ (n + 2 : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
  have hinv : 1 / (n + 2 : ℝ) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  linarith

private lemma unitPrefix_lt_one (n : ℕ) : unitPrefix n < 1 := by
  apply NNReal.coe_lt_coe.mp
  rw [unitPrefix_coe, NNReal.coe_one]
  have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
  linarith

private lemma unitPrefix_lt_one_real (n : ℕ) : (unitPrefix n : ℝ) < 1 := by
  exact_mod_cast unitPrefix_lt_one n

private lemma unitPrefix_le_one_real (n : ℕ) : (unitPrefix n : ℝ) ≤ 1 :=
  (unitPrefix_lt_one_real n).le

private lemma ae_noNegJump_isBridgeLaw (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂Q, NoNegJump f := by
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  have hfl1 : ∀ᵐ f : D 1 ℝ ∂Q, Function.leftLim f 1 = 0 :=
    IsBridgeLaw.ae_leftLim_one hT hX hint hpos hQ
  have hleft := ae_leftLim_le hT hX
  have hprefix : ∀ n : ℕ, ∀ᵐ f : D 1 ℝ ∂Q,
      NoNegJumpAt (unitPrefix n : ℝ)
        (BGW.Skorokhod.restrict (unitPrefix_le_one_real n) f) := by
    intro n
    let a := unitPrefix n
    have ha1 : (a : ℝ) < 1 := unitPrefix_lt_one_real n
    have ha0 : 0 < a := unitPrefix_pos n
    let B : Set (D (a : ℝ) ℝ) := {g | ¬ NoNegJumpAt (a : ℝ) g}
    have hB : MeasurableSet B := (measurableSet_noNegJumpAt ha1.le).compl
    have hpre : P ((fun ω => DLoc.restrict a (X ω)) ⁻¹' B) = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hleft)
      intro ω hω hgood
      exact hω (noNegJumpAt_restrict_of_forall (X ω) a hgood)
    have hQmap := hQ.prefix_law a ha1 ha0
    have hQR : Measurable (BGW.Skorokhod.restrict ha1.le) :=
      BGW.Skorokhod.measurable_restrict ha1.le
    have hpreQ : Q ((BGW.Skorokhod.restrict ha1.le) ⁻¹' B) = 0 := by
      rw [← Measure.map_apply hQR hB, hQmap]
      have hcomp : (fun ω => DLoc.restrict a (X ω)) = DLoc.restrict a ∘ X := rfl
      rw [hcomp, Measure.map_apply ((DLoc.measurable_restrict a).comp hX.measurable) hB]
      exact withDensity_absolutelyContinuous P _ hpre
    rw [ae_iff]
    have hset : {f : D 1 ℝ | ¬ NoNegJumpAt (unitPrefix n : ℝ)
        (BGW.Skorokhod.restrict (unitPrefix_le_one_real n) f)} =
        (BGW.Skorokhod.restrict ha1.le) ⁻¹' B := by
      ext f
      simp only [B, Set.mem_preimage, Set.mem_ofPred_eq]
      rfl
    rw [hset]
    exact hpreQ
  have hAll := ae_all_iff.mpr hprefix
  filter_upwards [hAll, hQ.terminal, hfl1] with f hf hterm hleft1
  intro t
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    rw [leftLim_eq_of_isBot hbot]
  · by_cases ht1 : (t : ℝ) = 1
    · have ht1' : t = (1 : unitInterval) := Subtype.ext ht1
      rw [ht1', hleft1, hterm]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
      have hε : 0 < 1 - (t : ℝ) := sub_pos.mpr htlt
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      let n : ℕ := k + 1
      have hdiv : 1 / ((n : ℝ) + 2) < 1 - (t : ℝ) := by
        have hden : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hle : (k : ℝ) + 1 < (n : ℝ) + 2 := by
          dsimp [n]
          push_cast
          linarith
        have hlt_div : 1 / ((n : ℝ) + 2) < 1 / ((k : ℝ) + 1) :=
          one_div_lt_one_div_of_lt hden hle
        exact hlt_div.trans hk
      have hta : (t : ℝ) ≤ (unitPrefix n : ℝ) := by
        rw [unitPrefix_coe]
        linarith
      exact leftLim_le_of_noNegJumpAt_restrict (unitPrefix_le_one_real n) f (hf n) hta

private lemma leftLim_addLinear (c : ℝ) (f : D 1 ℝ) (t : unitInterval) :
    Function.leftLim (addLinear c f) t = Function.leftLim f t + c * (t : ℝ) := by
  by_cases ht0 : (t : ℝ) = 0
  · have hbot : IsBot t := by
      intro u
      change (t : ℝ) ≤ (u : ℝ)
      rw [ht0]
      exact u.2.1
    rw [leftLim_eq_of_isBot hbot, leftLim_eq_of_isBot hbot]
    simp [addLinear]
  · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have hne : Filter.NeBot (nhdsWithin t (Set.Iio t)) :=
      nhdsLT_neBot_of_exists_lt (α := unitInterval)
        ⟨⟨0, le_rfl, zero_le_one⟩, htpos⟩
    have h1 : Filter.Tendsto (addLinear c f) (nhdsWithin t (Set.Iio t))
        (nhds (Function.leftLim (addLinear c f) t)) :=
      (isCadlag (addLinear c f)).tendsto_nhdsLT_leftLim t
    have h2 : Filter.Tendsto (addLinear c f) (nhdsWithin t (Set.Iio t))
        (nhds (Function.leftLim f t + c * (t : ℝ))) := by
      have hf : Filter.Tendsto f (nhdsWithin t (Set.Iio t))
          (nhds (Function.leftLim f t)) :=
        (isCadlag f).tendsto_nhdsLT_leftLim t
      have hc : Filter.Tendsto (fun s : unitInterval => c * (s : ℝ))
          (nhdsWithin t (Set.Iio t)) (nhds (c * (t : ℝ))) :=
        ((continuous_const.mul continuous_subtype_val).tendsto t).mono_left
          nhdsWithin_le_nhds
      have hadd := hf.add hc
      simpa [addLinear] using hadd
    exact tendsto_nhds_unique' hne h1 h2

private lemma noNegJump_addLinear_iff (c : ℝ) (f : D 1 ℝ) :
    NoNegJump (addLinear c f) ↔ NoNegJump f := by
  constructor
  · intro h t
    have ht := h t
    rw [leftLim_addLinear c f t] at ht
    have hval : addLinear c f t = f t + c * (t : ℝ) := rfl
    rw [hval] at ht
    linarith
  · intro h t
    rw [leftLim_addLinear c f t]
    have hval : addLinear c f t = f t + c * (t : ℝ) := rfl
    rw [hval]
    linarith [h t]



/-- Almost surely, the process on `[0,1]` has no negative jump. -/
theorem IsLevyProcess.ae_noNegJump (hT : T.Admissible) (hX : IsLevyProcess T X P) :
    ∀ᵐ ω ∂P, NoNegJump (DLoc.restrict 1 (X ω)) := by
  filter_upwards [ae_leftLim_le hT hX] with ω hω
  exact noNegJump_restrict_one_of_forall (X ω) hω

/-- Almost surely, the bridge to `x` has no negative jump. -/
theorem IsBridgeLawTo.ae_noNegJump (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) {x : ℝ} (hQ : IsBridgeLawTo X P x Q) :
    ∀ᵐ f ∂Q, NoNegJump f := by
  let Y : Ω → DLoc := fun ω => DLoc.addLinear (-x) (X ω)
  let T' : LevyTriple := { T with d := T.d + (-x) }
  have hT' : T'.Admissible :=
    ⟨hT.beta_nonneg, hT.measure_Iic_zero, hT.integrable_min, hT.infinite_variation⟩
  have hY : IsLevyProcess T' Y P := hX.addLinear (-x)
  have hYint : HasIntegrableCharFun Y P := hint.addLinear hX (-x)
  have hQ' : IsBridgeLaw Y P (Q.map (addLinear (-x))) := by
    simpa only [Y] using (isBridgeLawTo_iff hX x).mp hQ
  have hgood : ∀ᵐ g ∂Q.map (addLinear (-x)), NoNegJump g :=
    ae_noNegJump_isBridgeLaw hT' hY hYint hQ'
  rw [ae_map_iff (measurable_addLinear (-x)).aemeasurable measurableSet_noNegJump] at hgood
  filter_upwards [hgood] with f hf
  exact (noNegJump_addLinear_iff (-x) f).mp hf

/-- Almost surely, the excursion has no negative jump. -/
theorem IsBridgeLaw.ae_noNegJump_vervaatD (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂Q, NoNegJump (vervaatD f) := by
  have hpos : 0 < transitionDensity X P 1 0 := transitionDensity_one_pos hT hX hint 0
  have hsup := ae_runSup_pos hT hX
  filter_upwards [hQ.ae_isLoopExcursion hT hX hint hpos hsup] with f hf
  exact hf.2.2.2

end LevyMaps
