module

public import LevyMaps.Proofs.Theorem12.MapLimit
public import LevyMaps.Proofs.Theorem12.SeparatingPair
public import LevyMaps.Proofs.Theorem12.TreeCodeLimit
public import BGW.Probability.SkorokhodLift

/-!
# Separation in the limits of the maps
-/

set_option autoImplicit false

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}

private abbrev SeparationLimitsE : Type := (D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)

private lemma separationLimits_pathImage_bddBelow (f : D 1 ℝ) (s t : I) :
    BddBelow (f '' Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma separationLimits_pathImage_nonempty (f : D 1 ℝ) {s t : I} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty :=
  ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

private lemma separationLimits_pathInf_le {f : D 1 ℝ} {s t u : I} (hu : u ∈ Icc s t) :
    pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (separationLimits_pathImage_bddBelow f s t) ⟨u, hu, rfl⟩

private lemma separationLimits_le_pathInf {f : D 1 ℝ} {s t : I} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ pathInf f s t := by
  unfold pathInf
  apply le_csInf (separationLimits_pathImage_nonempty f hst)
  rintro y ⟨u, hu, rfl⟩
  exact hc u hu

private lemma separationLimits_nhdsLT_neBot_of_pos_path {r : I} (hr : (0 : I) < r) :
    NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

private lemma separationLimits_nhdsGT_inf_principal_neBot {S : Set I} (hne : S.Nonempty)
    (hbdd : BddBelow S) {v : I} (hv : sInf S = v) (hvS : v ∉ S) :
    NeBot (𝓝[>] v ⊓ 𝓟 S) := by
  rw [inf_principal_neBot_iff]
  intro U hU
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
  obtain ⟨O, hO, hOU⟩ := hU
  rw [Metric.mem_nhds_iff] at hO
  obtain ⟨ε, hε, hball⟩ := hO
  obtain ⟨s0, hs0⟩ := hne
  have hvs0 : v < s0 := by
    have hle : v ≤ s0 := hv ▸ csInf_le hbdd hs0
    exact lt_of_le_of_ne hle (fun h => hvS (h ▸ hs0))
  let cR : ℝ := min (s0 : ℝ) ((v : ℝ) + ε / 2)
  have hcR0 : 0 ≤ cR := le_min s0.2.1 (by linarith [v.2.1])
  have hcR1 : cR ≤ 1 := le_trans (min_le_left _ _) s0.2.2
  let c : I := ⟨cR, hcR0, hcR1⟩
  have hvc : (v : ℝ) < (c : ℝ) := by
    change (v : ℝ) < min (s0 : ℝ) ((v : ℝ) + ε / 2)
    exact lt_min hvs0 (by linarith)
  have hvc' : v < c := by
    change (v : ℝ) < (c : ℝ)
    exact hvc
  obtain ⟨y, hyS, hyc⟩ := exists_lt_of_csInf_lt ⟨s0, hs0⟩ (by rw [hv]; exact hvc')
  have hvy : v < y := by
    have hle : v ≤ y := hv ▸ csInf_le hbdd hyS
    exact lt_of_le_of_ne hle (fun h => hvS (h ▸ hyS))
  have hdist : dist y v < ε := by
    rw [Subtype.dist_eq, Real.dist_eq]
    have hycR : (y : ℝ) < cR := hyc
    have hcRle : cR ≤ (v : ℝ) + ε / 2 := min_le_right _ _
    have hvyR : (v : ℝ) < (y : ℝ) := hvy
    rw [abs_of_nonneg (by linarith : 0 ≤ (y : ℝ) - (v : ℝ))]
    linarith
  exact ⟨y, hOU ⟨hball hdist, hvy⟩, hyS⟩

private lemma separationLimits_ae_of_ae_map {α β : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α]
    [TopologicalSpace β] [PolishSpace β] [MeasurableSpace β] [BorelSpace β]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → β} (hf : Measurable f)
    {p : β → Prop} (hp : ∀ᵐ x ∂μ, p (f x)) :
    ∀ᵐ y ∂μ.map f, p y := by
  obtain ⟨G, hGp, hGmeas, hG0⟩ : ∃ G : Set α, G ⊆ {x | p (f x)} ∧ MeasurableSet G ∧ μ Gᶜ = 0 := by
    refine ⟨(toMeasurable μ {x | ¬ p (f x)})ᶜ, ?_, (measurableSet_toMeasurable _ _).compl, ?_⟩
    · intro x hx
      by_contra hbad
      exact hx (subset_toMeasurable μ {x | ¬ p (f x)} hbad)
    · rw [compl_compl, measure_toMeasurable]
      exact hp
  have hSana : AnalyticSet (f '' G) := hGmeas.analyticSet_image hf
  have hSnm : NullMeasurableSet (f '' G) (μ.map f) :=
    nullMeasurableSet_of_analyticSet hSana _
  have h0 : (μ.map f) (f '' G)ᶜ = 0 := by
    rw [Measure.map_apply₀ hf.aemeasurable hSnm.compl]
    exact measure_mono_null (fun x hx hxG => hx (mem_image_of_mem f hxG)) hG0
  rw [ae_iff]
  apply le_antisymm _ zero_le
  calc
    (μ.map f) {y | ¬ p y} ≤ (μ.map f) (f '' G)ᶜ := by
      apply measure_mono
      intro y hy
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and] at hy ⊢
      intro x hx hxy
      have hpy : p (f x) := hGp hx
      rw [hxy] at hpy
      exact hy hpy
    _ = 0 := h0

/-- The relation `SamePoint` in terms of the first return to the level before the jump. -/
theorem samePoint_iff_first_return {f : D 1 ℝ} (hf : NoNegJump f) {a b : I} (hab : a ≤ b) :
    SamePoint f a b ↔ (f a = f b ∧ f a = pathInf f a b) ∨
      (Function.leftLim f a < f a ∧ IsLeast {t : I | a < t ∧ f t = Function.leftLim f a} b) := by
  have hinf_iff : f a = pathInf f a b ↔ ∀ t, a ≤ t → t ≤ b → f a ≤ f t := by
    constructor
    · intro heq t hat htb
      rw [heq]
      exact separationLimits_pathInf_le (f := f) ⟨hat, htb⟩
    · intro hle
      apply le_antisymm
      · exact separationLimits_le_pathInf hab fun u hu => hle u hu.1 hu.2
      · exact separationLimits_pathInf_le (f := f) ⟨le_rfl, hab⟩
  unfold SamePoint
  rw [hinf_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩)
    · exact Or.inl ⟨h1, h2⟩
    · refine Or.inr ⟨h1, ?_⟩
      refine ⟨⟨h2, h3⟩, ?_⟩
      intro t ht
      by_contra hnot
      have hlt : t < b := lt_of_not_ge hnot
      have h4t := h4 t ht.1.le hlt
      rw [ht.2] at h4t
      exact lt_irrefl _ h4t
  · rintro (⟨h1, h2⟩ | ⟨hlt, hleast⟩)
    · exact Or.inl ⟨h1, h2⟩
    · obtain ⟨hab_lt, hfb⟩ := hleast.1
      refine Or.inr ⟨hlt, hab_lt, hfb, ?_⟩
      intro t hat htb
      by_contra hnot
      have hnot' : f t ≤ Function.leftLim f a := le_of_not_gt hnot
      let S : Set I := {s : I | a ≤ s ∧ f s ≤ Function.leftLim f a}
      have htS : t ∈ S := ⟨hat, hnot'⟩
      have hne : S.Nonempty := ⟨t, htS⟩
      have hbdd : BddBelow S := ⟨a, fun s hs => hs.1⟩
      let v : I := sInf S
      have hv_le_t : v ≤ t := csInf_le hbdd htS
      have ha_le_v : a ≤ v := le_csInf hne (fun s hs => hs.1)
      have ha_not_mem : a ∉ S := by
        intro haS
        have := haS.2
        linarith
      have hav : a < v := by
        by_contra hcon
        have hva : v ≤ a := le_of_not_gt hcon
        have hveq : v = a := le_antisymm hva ha_le_v
        have hvS : v ∉ S := by rwa [hveq]
        let separationLimitsNeBotRight : NeBot (𝓝[>] v ⊓ 𝓟 S) :=
          separationLimits_nhdsGT_inf_principal_neBot hne hbdd rfl hvS
        have hlim : Tendsto f (𝓝[>] v ⊓ 𝓟 S) (𝓝 (f v)) :=
          ((isCadlag f).isRightContinuous v).mono_left inf_le_left
        have hev : ∀ᶠ s in (𝓝[>] v ⊓ 𝓟 S), f s ≤ Function.leftLim f a :=
          Filter.Eventually.filter_mono inf_le_right
            (Filter.eventually_principal.mpr fun s hs => hs.2)
        have hfv : f v ≤ Function.leftLim f a := le_of_tendsto hlim hev
        have hfv' : f a ≤ Function.leftLim f a := by rwa [hveq] at hfv
        linarith
      have hfv_le : f v ≤ Function.leftLim f a := by
        by_cases hvS : v ∈ S
        · exact hvS.2
        · let separationLimitsNeBotRightAgain : NeBot (𝓝[>] v ⊓ 𝓟 S) :=
            separationLimits_nhdsGT_inf_principal_neBot hne hbdd rfl hvS
          have hlim : Tendsto f (𝓝[>] v ⊓ 𝓟 S) (𝓝 (f v)) :=
            ((isCadlag f).isRightContinuous v).mono_left inf_le_left
          have hev : ∀ᶠ s in (𝓝[>] v ⊓ 𝓟 S), f s ≤ Function.leftLim f a :=
            Filter.Eventually.filter_mono inf_le_right
              (Filter.eventually_principal.mpr fun s hs => hs.2)
          exact le_of_tendsto hlim hev
      have hleft_ge : Function.leftLim f a ≤ Function.leftLim f v := by
        have hvpos : (0 : I) < v :=
          lt_of_le_of_lt (show (0 : I) ≤ a from a.2.1) hav
        let separationLimitsNeBotLeft : NeBot (𝓝[<] v) :=
          separationLimits_nhdsLT_neBot_of_pos_path hvpos
        have hlim := (isCadlag f).tendsto_nhdsLT_leftLim v
        apply ge_of_tendsto hlim
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hav)] with s hsv has
        by_contra hcon
        have hcon' : f s < Function.leftLim f a := lt_of_not_ge hcon
        have hsS : s ∈ S := ⟨has.le, hcon'.le⟩
        have hvs : v ≤ s := csInf_le hbdd hsS
        exact (not_lt_of_ge hvs) hsv
      have hfv_eq : f v = Function.leftLim f a :=
        le_antisymm hfv_le (le_trans hleft_ge (hf v))
      have hv_mem : v ∈ {t : I | a < t ∧ f t = Function.leftLim f a} := ⟨hav, hfv_eq⟩
      have hbv : b ≤ v := hleast.2 hv_mem
      exact (not_lt_of_ge (le_trans hbv hv_le_t)) htb


private lemma separationLimits_true_of_prob {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] : True := trivial

private lemma separationLimits_sub_max_eq_min_sub (a b c : ℝ) :
    a - max b c = min (a - b) (a - c) := by
  rcases le_total b c with h | h
  · rw [max_eq_right h, min_eq_right (by linarith)]
  · rw [max_eq_left h, min_eq_left (by linarith)]

/-- The separation property written with a minimum of two differences. -/
theorem separates_iff_min {f : D 1 ℝ} {z : I → ℝ} {d : I → I → ℝ} :
    Separates f z d ↔ ∀ a u b : I, SeparatingPair f a u b → ∀ t : I, t < a ∨ b < t →
      min (z u - z a) (z u - z b) ≤ d u t := by
  unfold Separates
  simp only [separationLimits_sub_max_eq_min_sub]
  constructor
  · intro h a u b hpair t hout
    exact h a u b t hpair hout
  · intro h a u b t hpair hout
    exact h a u b hpair t hout


private lemma separationLimits_gridMatrix_eq_gridPath (n : ℕ) (x : ℕ → ℕ → ℝ) (s t : I) :
    gridMatrix n x (s, t) = gridPath n (fun i => gridPath n (x i) t) s := by
  change (∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
    gridWeight n i s * gridWeight n l t * x i l) =
    ∑ i ∈ Finset.range (n + 1),
      gridWeight n i s * ∑ l ∈ Finset.range (n + 1), gridWeight n l t * x i l
  simp only [Finset.mul_sum, mul_assoc]

private lemma separationLimits_gridMatrix_div {n : ℕ} (hn : 0 < n) (x : ℕ → ℕ → ℝ) {i l : ℕ}
    (s t : I) (hs : (s : ℝ) = i / n) (ht : (t : ℝ) = l / n) :
    gridMatrix n x (s, t) = x i l := by
  rw [separationLimits_gridMatrix_eq_gridPath, gridPath_div hn _ s hs, gridPath_div hn _ t ht]

private lemma separationLimits_continuousMap_tendsto_apply
    {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {F : ℕ → C(X, ℝ)} {g : C(X, ℝ)}
    (hF : Tendsto F atTop (𝓝 g)) {x : ℕ → X} {y : X}
    (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun j => F j (x j)) atTop (𝓝 (g y)) := by
  have hdist : Tendsto (fun j => dist (F j) g) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hF
  have hgx : Tendsto (fun j => g (x j)) atTop (𝓝 (g y)) :=
    (g.continuous.tendsto y).comp hx
  have h2 : Tendsto (fun j => dist (g (x j)) (g y)) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hgx
  have hsum : Tendsto (fun j => dist (F j) g + dist (g (x j)) (g y)) atTop (𝓝 0) := by
    simpa using hdist.add h2
  have hle : ∀ j, dist (F j (x j)) (g y) ≤ dist (F j) g + dist (g (x j)) (g y) := by
    intro j
    calc dist (F j (x j)) (g y)
        ≤ dist (F j (x j)) (g (x j)) + dist (g (x j)) (g y) := dist_triangle _ _ _
      _ ≤ dist (F j) g + dist (g (x j)) (g y) := by
          gcongr
          exact ContinuousMap.dist_apply_le_dist (f := F j) (g := g) (x j)
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) hle hsum)

private noncomputable def separationLimits_gridPt (M i : ℕ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((i : ℝ) / (M : ℝ))

private lemma separationLimits_gridPt_coe {M i : ℕ} (hM : 0 < M) (hi : i ≤ M) :
    (separationLimits_gridPt M i : ℝ) = (i : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hmem : (i : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg i) hMpos.le, ?_⟩
    exact (div_le_one hMpos).mpr (by exact_mod_cast hi)
  rw [separationLimits_gridPt, Set.coe_projIcc, min_eq_right hmem.2, max_eq_right hmem.1]

private lemma separationLimits_tendsto_gridPt {M i : ℕ → ℕ} {s : I}
    (his : Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun j => separationLimits_gridPt (M j) (i j)) atTop (𝓝 s) := by
  have hproj : Tendsto (fun j => Set.projIcc (0 : ℝ) 1 zero_le_one ((i j : ℝ) / (M j : ℝ)))
      atTop (𝓝 (Set.projIcc (0 : ℝ) 1 zero_le_one (s : ℝ))) :=
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).tendsto (s : ℝ)).comp his
  have hseq : Set.projIcc (0 : ℝ) 1 zero_le_one (s : ℝ) = s := by
    rw [Set.projIcc_of_mem zero_le_one s.2]
  rw [hseq] at hproj
  simpa [separationLimits_gridPt] using hproj

private lemma separationLimits_tendsto_gridPath_apply
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {x : ℕ → ℕ → ℝ} {Z : C(I, ℝ)}
    (hZ : Tendsto (fun j => gridPath (M j) (x j)) atTop (𝓝 Z))
    {i : ℕ → ℕ} {s : I} (hi : ∀ᶠ j in atTop, i j ≤ M j)
    (his : Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun j => x j (i j)) atTop (𝓝 (Z s)) := by
  have hMpos : ∀ᶠ j in atTop, 0 < M j := hM.eventually_gt_atTop 0
  have hp : Tendsto (fun j => separationLimits_gridPt (M j) (i j)) atTop (𝓝 s) :=
    separationLimits_tendsto_gridPt his
  have hval : Tendsto (fun j => gridPath (M j) (x j) (separationLimits_gridPt (M j) (i j)))
      atTop (𝓝 (Z s)) :=
    separationLimits_continuousMap_tendsto_apply hZ hp
  have hcongr : (fun j => gridPath (M j) (x j) (separationLimits_gridPt (M j) (i j)))
      =ᶠ[atTop] (fun j => x j (i j)) := by
    filter_upwards [hMpos, hi] with j hMj hij
    exact gridPath_div hMj (x j) (separationLimits_gridPt (M j) (i j))
      (separationLimits_gridPt_coe hMj hij)
  exact hval.congr' hcongr

private lemma separationLimits_tendsto_gridMatrix_apply
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {x : ℕ → ℕ → ℕ → ℝ} {C : C(I × I, ℝ)}
    (hC : Tendsto (fun j => gridMatrix (M j) (x j)) atTop (𝓝 C))
    {i l : ℕ → ℕ} {s u : I} (hi : ∀ᶠ j in atTop, i j ≤ M j) (hl : ∀ᶠ j in atTop, l j ≤ M j)
    (his : Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ)))
    (hlu : Tendsto (fun j => (l j : ℝ) / (M j : ℝ)) atTop (𝓝 (u : ℝ))) :
    Tendsto (fun j => x j (i j) (l j)) atTop (𝓝 (C (s, u))) := by
  have hMpos : ∀ᶠ j in atTop, 0 < M j := hM.eventually_gt_atTop 0
  have hp : Tendsto (fun j => separationLimits_gridPt (M j) (i j)) atTop (𝓝 s) :=
    separationLimits_tendsto_gridPt his
  have hq : Tendsto (fun j => separationLimits_gridPt (M j) (l j)) atTop (𝓝 u) :=
    separationLimits_tendsto_gridPt hlu
  have hpair : Tendsto (fun j => (separationLimits_gridPt (M j) (i j),
      separationLimits_gridPt (M j) (l j))) atTop (𝓝 (s, u)) := hp.prodMk_nhds hq
  have hval : Tendsto (fun j => gridMatrix (M j) (x j)
      (separationLimits_gridPt (M j) (i j), separationLimits_gridPt (M j) (l j)))
      atTop (𝓝 (C (s, u))) :=
    separationLimits_continuousMap_tendsto_apply hC hpair
  have hcongr : (fun j => gridMatrix (M j) (x j)
      (separationLimits_gridPt (M j) (i j), separationLimits_gridPt (M j) (l j)))
      =ᶠ[atTop] (fun j => x j (i j) (l j)) := by
    filter_upwards [hMpos, hi, hl] with j hMj hij hlj
    exact separationLimits_gridMatrix_div hMj (x j)
      (separationLimits_gridPt (M j) (i j)) (separationLimits_gridPt (M j) (l j))
      (separationLimits_gridPt_coe hMj hij) (separationLimits_gridPt_coe hMj hlj)
  exact hval.congr' hcongr

/-- The separation property passes to the limits of coded maps. -/
theorem separates_of_treeCode {f : D 1 ℝ} {z : C(I, ℝ)} {c : C(I × I, ℝ)} (hf : RegularExcursion f)
    {M : ℕ → ℕ} {r : ℕ → ℝ} (hM : Tendsto M atTop atTop) (hr : Tendsto r atTop atTop) {t : ℕ → TreeCode}
    {d : ℕ → ℕ → ℕ → ℕ} (hsize : ∀ j, (t j).size = M j) (hd : ∀ j, (t j).IsCornerDist (d j))
    (hpath : Tendsto (fun j => wordPath (M j) (r j) (t j).word) atTop (𝓝 f))
    (hz : Tendsto (fun j => gridPath (M j) fun i => ((t j).label i : ℝ) / √(2 * r j)) atTop (𝓝 z))
    (hc : Tendsto (fun j => gridMatrix (M j) fun i l => (d j i l : ℝ) / √(2 * r j)) atTop (𝓝 c)) :
    Separates f z fun s u => c (s, u) := by
  classical
  have hzseq : ∀ (i : ℕ → ℕ) (s : I), (∀ᶠ j in atTop, i j ≤ M j) →
      Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ)) →
      Tendsto (fun j => ((t j).label (i j) : ℝ) / √(2 * r j)) atTop (𝓝 (z s)) := by
    intro i s hi his
    simpa using separationLimits_tendsto_gridPath_apply hM hz hi his
  have hDseq : ∀ (i l : ℕ → ℕ) (s u : I), (∀ᶠ j in atTop, i j ≤ M j) →
      (∀ᶠ j in atTop, l j ≤ M j) →
      Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ)) →
      Tendsto (fun j => (l j : ℝ) / (M j : ℝ)) atTop (𝓝 (u : ℝ)) →
      Tendsto (fun j => (d j (i j) (l j) : ℝ) / √(2 * r j)) atTop (𝓝 (c (s, u))) := by
    intro i l s u hi hl his hlu
    simpa using separationLimits_tendsto_gridMatrix_apply hM hc hi hl his hlu
  refine separates_of_tendsto (f := f) (N := M) (r := r) (k := fun j => (t j).word)
    (z := fun s => z s) (d := fun s u => c (s, u))
    (zn := fun j i => ((t j).label i : ℝ) / √(2 * r j))
    (dn := fun j i l => (d j i l : ℝ) / √(2 * r j))
    hf hM hr hpath ?_ ?_ ?_
  · intro i s hi his
    have hi' : ∀ᶠ j in atTop, i j ≤ M j := hi.mono fun j hj => le_of_lt hj
    simpa using hzseq i s hi' his
  · intro i l s u hi hl his hlu
    have hi' : ∀ᶠ j in atTop, i j ≤ M j := hi.mono fun j hj => le_of_lt hj
    have hl' : ∀ᶠ j in atTop, l j ≤ M j := hl.mono fun j hj => le_of_lt hj
    simpa using hDseq i l s u hi' hl' his hlu
  · intro j p q hpq hqM hCI i l hpi hil hlM houtside
    have hint := (hd j).label_le p q hpq (by rw [hsize j]; exact hqM)
      (by simpa [hsize j] using hCI) i l hpi hil
      (by rw [hsize j]; exact hlM) houtside
    by_cases hrj : 0 < r j
    · have hRj : 0 < √(2 * r j) := Real.sqrt_pos.mpr (by linarith)
      have hcast : ((t j).label i : ℝ) - max ((t j).label p : ℝ) ((t j).label q : ℝ) ≤
          (d j i l : ℝ) := by
        have h1 : (((t j).label i - max ((t j).label p) ((t j).label q) : ℤ) : ℝ) ≤
            (d j i l : ℝ) := by exact_mod_cast hint
        simpa only [Int.cast_sub, Int.cast_max] using h1
      calc ((t j).label i : ℝ) / √(2 * r j) -
            max (((t j).label p : ℝ) / √(2 * r j)) (((t j).label q : ℝ) / √(2 * r j))
          = ((t j).label i : ℝ) / √(2 * r j) -
              max ((t j).label p : ℝ) ((t j).label q : ℝ) / √(2 * r j) := by
              rw [max_div_div_right hRj.le]
        _ = (((t j).label i : ℝ) - max ((t j).label p : ℝ) ((t j).label q : ℝ)) /
              √(2 * r j) := by rw [← sub_div]
        _ ≤ (d j i l : ℝ) / √(2 * r j) :=
              div_le_div_of_nonneg_right hcast hRj.le
    · have hrj' : r j ≤ 0 := le_of_not_gt hrj
      have hsqrt0 : √(2 * r j) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
      simp [hsqrt0]


private lemma separationLimits_polishSpace_E : PolishSpace SeparationLimitsE :=
  let _separationLimitsSep : TopologicalSpace.SeparableSpace SeparationLimitsE := inferInstance
  let _separationLimitsComplete : TopologicalSpace.IsCompletelyMetrizableSpace SeparationLimitsE :=
    inferInstance
  inferInstance

private lemma separationLimits_separates_of_tendsto_codes
    {M : ℕ → ℕ} {r : ℕ → ℝ} (hM : Tendsto M atTop atTop) (hr : Tendsto r atTop atTop)
    {X : ℕ → SeparationLimitsE}
    {Y : SeparationLimitsE}
    (hconv : Tendsto X atTop (𝓝 Y))
    (hcode : ∀ j, ∃ (t : TreeCode) (d : ℕ → ℕ → ℕ), t.size = M j ∧ t.IsCornerDist d ∧
      (X j).1.1 = wordPath (M j) (r j) t.word ∧
      (X j).1.2 = gridPath (M j) (fun i => (t.label i : ℝ) / √(2 * r j)) ∧
      (X j).2 = gridMatrix (M j) fun i l => (d i l : ℝ) / √(2 * r j))
    (hreg : RegularExcursion Y.1.1) :
    Separates Y.1.1 Y.1.2 fun s t => Y.2 (s, t) := by
  classical
  choose t d ht using hcode
  have hpath : Tendsto (fun j => wordPath (M j) (r j) (t j).word) atTop (𝓝 Y.1.1) := by
    have hcont : Continuous (fun x : SeparationLimitsE => x.1.1) :=
      continuous_fst.comp continuous_fst
    exact (hcont.continuousAt.tendsto.comp hconv).congr (fun j => (ht j).2.2.1)
  have hz : Tendsto (fun j => gridPath (M j) fun i =>
      ((t j).label i : ℝ) / √(2 * r j)) atTop (𝓝 Y.1.2) := by
    have hcont : Continuous (fun x : SeparationLimitsE => x.1.2) :=
      continuous_snd.comp continuous_fst
    exact (hcont.continuousAt.tendsto.comp hconv).congr (fun j => (ht j).2.2.2.1)
  have hc : Tendsto (fun j => gridMatrix (M j) fun i l =>
      (d j i l : ℝ) / √(2 * r j)) atTop (𝓝 Y.2) := by
    have hcont : Continuous (fun x : SeparationLimitsE => x.2) := continuous_snd
    exact (hcont.continuousAt.tendsto.comp hconv).congr (fun j => (ht j).2.2.2.2)
  exact separates_of_treeCode hreg hM hr (fun j => (ht j).1) (fun j => (ht j).2.1)
    hpath hz hc

/-- The separation property holds almost surely for every limit in law of coded maps. -/
theorem ae_separates_of_jointLaw {M : ℕ → ℕ} {r : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    (hr : Tendsto r atTop atTop)
    {Λ' : ℕ → ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))}
    {Λ : ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))}
    (hcode : ∀ j, ∀ᵐ x ∂(Λ' j : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))),
      ∃ (t : TreeCode) (d : ℕ → ℕ → ℕ), t.size = M j ∧ t.IsCornerDist d ∧
        x.1.1 = wordPath (M j) (r j) t.word ∧
        x.1.2 = gridPath (M j) (fun i => (t.label i : ℝ) / √(2 * r j)) ∧
        x.2 = gridMatrix (M j) fun i l => (d i l : ℝ) / √(2 * r j))
    (hreg : ∀ᵐ x ∂(Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))), RegularExcursion x.1.1)
    (hlim : Tendsto Λ' atTop (𝓝 Λ)) :
    ∀ᵐ x ∂(Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))),
      Separates x.1.1 x.1.2 fun s t => x.2 (s, t) := by
  classical
  have separationLimitsPolishE : PolishSpace SeparationLimitsE :=
    separationLimits_polishSpace_E
  obtain ⟨X, Y, hXmeas, hYmeas, hXlaw, hYlaw, hconv⟩ :=
    BGW.Probability.exists_tendsto_ae_of_tendsto (S := SeparationLimitsE) hlim
  have hcode_ae : ∀ᵐ ω ∂(volume : Measure unitInterval), ∀ j,
      ∃ (t : TreeCode) (d : ℕ → ℕ → ℕ), t.size = M j ∧ t.IsCornerDist d ∧
        (X j ω).1.1 = wordPath (M j) (r j) t.word ∧
        (X j ω).1.2 = gridPath (M j) (fun i => (t.label i : ℝ) / √(2 * r j)) ∧
        (X j ω).2 = gridMatrix (M j) fun i l => (d i l : ℝ) / √(2 * r j) := by
    rw [ae_all_iff]
    intro j
    have hj := hcode j
    rw [← hXlaw j] at hj
    simpa using ae_of_ae_map (hXmeas j).aemeasurable hj
  have hreg_ae : ∀ᵐ ω ∂(volume : Measure unitInterval), RegularExcursion (Y ω).1.1 := by
    have h := hreg
    rw [← hYlaw] at h
    exact ae_of_ae_map hYmeas.aemeasurable h
  have hYsep : ∀ᵐ ω ∂(volume : Measure unitInterval),
      Separates (Y ω).1.1 (Y ω).1.2 fun s t => (Y ω).2 (s, t) := by
    filter_upwards [hconv, hcode_ae, hreg_ae] with ω hconvω hcodeω hregω
    exact separationLimits_separates_of_tendsto_codes hM hr hconvω hcodeω hregω
  have h := separationLimits_ae_of_ae_map (μ := (volume : Measure unitInterval)) (f := Y)
    hYmeas (p := fun x : SeparationLimitsE => Separates x.1.1 x.1.2 fun s t => x.2 (s, t))
    hYsep
  rwa [hYlaw] at h


/-- A limit in law of the rescaled maps is coded by a pseudo-distance with the separation property. -/
theorem exists_separates_of_mapLaw {Q : ProbabilityMeasure (D 1 ℝ)} (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, DependsOnFaceDegrees (μ k)) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ν : ProbabilityMeasure MeasuredGHSpace.{0}}
    (hν : Tendsto (fun j => rescaledMapLaw (μ (φ j)) (r (φ j)) (hr (φ j))) atTop (𝓝 ν)) :
    ∃ Λ : ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)),
      (Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))).map Prod.fst = L ∧
      Λ.map (fun x => codeSpace x.2) = ν ∧
      ∀ᵐ x ∂(Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))), x.2 ∈ pseudometricCodes ∧
        Separates x.1.1 x.1.2 fun s t => x.2 (s, t) := by
  classical
  have hLlaw : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L := hL
  obtain ⟨κ, hκ_markov, hL_eq, -⟩ := hL
  have separationLimitsMarkovKernel : IsMarkovKernel κ := hκ_markov
  have separationLimitsLProb : IsProbabilityMeasure L := by
    rw [hL_eq]
    infer_instance
  have hNφ : StrictMono (fun k => N (φ k)) := fun i j hij => hN (hφ hij)
  have hrposφ : ∀ k, 0 < r (φ k) := fun k => hr (φ k)
  have hrφ : Tendsto (fun k => r (φ k)) atTop atTop := hr'.comp hφ.tendsto_atTop
  have hBφ : Tendsto (fun k => bridgePathLaw (μ (φ k)) (r (φ k))) atTop (𝓝 Q) :=
    hB.comp hφ.tendsto_atTop
  obtain ⟨χ, Λ, hχ, hΛfst, hΛae, hconv⟩ :=
    exists_subseq_tendsto_codeSpace (T := T) (X := X) (P := P) (Q := Q)
      hT hX hint hQ hLlaw hNφ (fun k => μ (φ k)) (fun k => hμ (φ k))
      hrposφ hrφ hBφ
  have hνχ : Tendsto (fun j => rescaledMapLaw (μ (φ (χ j))) (r (φ (χ j))) (hr (φ (χ j))))
      atTop (𝓝 ν) := hν.comp hχ.tendsto_atTop
  have hΛcode : Λ.map (fun x => codeSpace x.2) = ν := tendsto_nhds_unique hconv hνχ
  have hprob : True := separationLimits_true_of_prob (μ := P)
  cases hprob
  refine ⟨Λ, hΛfst, hΛcode, ?_⟩
  filter_upwards [hΛae] with x hx
  exact ⟨hx.1, hx.2.2⟩


end LevyMaps
