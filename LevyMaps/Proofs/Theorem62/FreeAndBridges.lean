module

public import LevyMaps.Proofs.Theorem62.WeightTransfer
public import LevyMaps.Proofs.Theorem62.Reduction
public import LevyMaps.Proofs.Levy.DensityPositive
public import LevyMaps.Proofs.Levy.BridgeConvergence
public import LevyMaps.Proofs.Levy.ProcessConvergence
public import LevyMaps.Proofs.Levy.DyadicCover

/-!
# Theorem 6.2 for the process and its bridges, from the bridges to `0`
-/

@[expose] public section

namespace LevyMaps

open Set Filter MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal Topology unitInterval

private lemma freeAndBridges_map_withDensity_comp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (f : α → β) (hf : Measurable f)
    (g : β → ENNReal) (hg : Measurable g) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs]
  rw [← lintegral_indicator (hf hs), ← lintegral_indicator hs]
  rw [lintegral_map (hg.indicator hs) hf]
  apply lintegral_congr
  intro x
  by_cases hx : f x ∈ s <;> simp [hx]

private lemma freeAndBridges_density_inv {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 < u x) :
    μ = (μ.withDensity (fun x => ENNReal.ofReal (u x))).withDensity
      (fun x => ENNReal.ofReal ((u x)⁻¹)) := by
  have hfu : Measurable (fun x => ENNReal.ofReal (u x)) :=
    ENNReal.measurable_ofReal.comp hu
  have hfinv : Measurable (fun x => ENNReal.ofReal ((u x)⁻¹)) :=
    ENNReal.measurable_ofReal.comp hu.inv
  rw [← withDensity_mul μ hfu hfinv]
  have hprod : ((fun x => ENNReal.ofReal (u x)) * (fun x => ENNReal.ofReal ((u x)⁻¹))) =
      fun _ => 1 := by
    funext x
    simp only [Pi.mul_apply]
    rw [ENNReal.ofReal_inv_of_pos (hu0 x)]
    exact ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (hu0 x)).ne' ENNReal.ofReal_ne_top
  have hconst : (fun _ : α => (1 : ENNReal)) = 1 := by
    funext x
    rfl
  rw [hprod, hconst, withDensity_one]

private lemma freeAndBridges_density_ratio {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hu0 : ∀ x, 0 < u x) :
    μ.withDensity (fun x => ENNReal.ofReal (v x)) =
      (μ.withDensity (fun x => ENNReal.ofReal (u x))).withDensity
        (fun x => ENNReal.ofReal (v x / u x)) := by
  have hfu : Measurable (fun x => ENNReal.ofReal (u x)) :=
    ENNReal.measurable_ofReal.comp hu
  have hfdiv : Measurable (fun x => ENNReal.ofReal (v x / u x)) :=
    ENNReal.measurable_ofReal.comp (hv.div hu)
  rw [← withDensity_mul μ hfu hfdiv]
  congr 1
  funext x
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (hu0 x).le]
  congr 1
  field_simp [(hu0 x).ne']

private lemma freeAndBridges_stop_density_glue {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {μ ν : Measure (D 1 ℝ)} {F : D a ℝ → ENNReal} {G : D 1 ℝ → ENNReal}
    (hG : Measurable G)
    (hFG : ∀ g : D a ℝ, G (extendConst ha0 ha1 g) = F g)
    (hGstop : ∀ f : D 1 ℝ, G (stop a f) = G f)
    (h : μ.map (restrict ha1) = (ν.map (restrict ha1)).withDensity F) :
    μ.map (stop a) = (ν.withDensity G).map (stop a) := by
  have hFGfun : F = G ∘ extendConst ha0 ha1 := by
    funext g
    exact (hFG g).symm
  have hGstopfun : G ∘ stop a = G := by
    funext f
    exact hGstop f
  have hmeas_restrict : Measurable (restrict ha1) := measurable_restrict ha1
  have hmeas_ext : Measurable (extendConst ha0 ha1) :=
    (lipschitzWith_one_extendConst (T := (1 : ℝ)) (E := ℝ) ha0 ha1).continuous.measurable
  have hmeas_stop : Measurable (stop (T := (1 : ℝ)) (E := ℝ) a) := by
    have hfun : stop (T := (1 : ℝ)) (E := ℝ) a =
        (extendConst ha0 ha1) ∘ (restrict ha1) := by
      funext f
      exact stop_eq_extendConst_restrict ha0 ha1 f
    rw [hfun]
    exact hmeas_ext.comp hmeas_restrict
  have hpush : ∀ {ρ : Measure (D 1 ℝ)},
      (ρ.map (restrict ha1)).map (extendConst ha0 ha1) = ρ.map (stop a) := by
    intro ρ
    rw [Measure.map_map hmeas_ext hmeas_restrict]
    congr 1
    funext f
    exact (stop_eq_extendConst_restrict ha0 ha1 f).symm
  calc
    μ.map (stop a) = (μ.map (restrict ha1)).map (extendConst ha0 ha1) := hpush.symm
    _ = ((ν.map (restrict ha1)).withDensity (G ∘ extendConst ha0 ha1)).map
          (extendConst ha0 ha1) := by rw [h, hFGfun]
    _ = ((ν.map (restrict ha1)).map (extendConst ha0 ha1)).withDensity G :=
      freeAndBridges_map_withDensity_comp (ν.map (restrict ha1)) (extendConst ha0 ha1)
        hmeas_ext G hG
    _ = (ν.map (stop a)).withDensity G := by rw [hpush]
    _ = (ν.withDensity (G ∘ stop a)).map (stop a) :=
      (freeAndBridges_map_withDensity_comp ν (stop a) hmeas_stop G hG).symm
    _ = (ν.withDensity G).map (stop a) := by rw [hGstopfun]

private lemma freeAndBridges_tendstoInDistribution_map
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Y : ∀ n, Ω n → D 1 ℝ} {Y' : Ω' → D 1 ℝ}
    (h : TendstoInDistribution Y atTop Y' P P') :
    TendstoInDistribution (fun _ f => f) atTop (fun f => f)
      (fun n => (P n).map (Y n)) (P'.map Y') := by
  refine ⟨fun _ => measurable_id.aemeasurable, measurable_id.aemeasurable, ?_⟩
  have hmap : ∀ {μ : Measure (D 1 ℝ)}, μ.map (fun f : D 1 ℝ => f) = μ :=
    fun {_} => Measure.map_id
  simpa only [hmap] using h.tendsto

private lemma freeAndBridges_isBridgeLawTo_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)} (hQ : IsBridgeLaw X P Q) :
    IsBridgeLawTo X P 0 Q where
  isProbabilityMeasure := hQ.isProbabilityMeasure
  terminal := hQ.terminal
  prefix_law a ha h0 := by simpa only [zero_sub] using hQ.prefix_law a ha h0

private lemma freeAndBridges_tendstoUniformly_const {c : ℕ → ℝ} {c' : ℝ}
    (hc : Tendsto c atTop (𝓝 c')) :
    TendstoUniformly (fun n (_ : ℝ) => c n) (fun _ : ℝ => c') atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  exact (Metric.tendsto_nhds.mp hc ε hε).mono fun n hn _ => by
    simpa [Real.dist_eq, dist_comm] using hn

private lemma freeAndBridges_tendstoUniformlyOn_mul {α : Type*} [TopologicalSpace α]
    {f g : ℕ → α → ℝ} {f' g' : α → ℝ} {K : Set α} (hK : IsCompact K)
    (hf : TendstoUniformlyOn f f' atTop K) (hg : TendstoUniformlyOn g g' atTop K)
    (hf_cont : Continuous f') (hg_cont : Continuous g') :
    TendstoUniformlyOn (fun n y => f n y * g n y) (fun y => f' y * g' y) atTop K := by
  obtain ⟨Cf, hCf⟩ := hK.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn hg_cont.continuousOn
  let Cf' : ℝ := max Cf 0
  let Cg' : ℝ := max Cg 0
  have hCf'_nonneg : 0 ≤ Cf' := le_max_right _ _
  have hCg'_nonneg : 0 ≤ Cg' := le_max_right _ _
  have hCf' : ∀ y ∈ K, |f' y| ≤ Cf' := fun y hy => (hCf y hy).trans (le_max_left _ _)
  have hCg' : ∀ y ∈ K, |g' y| ≤ Cg' := fun y hy => (hCg y hy).trans (le_max_left _ _)
  have hf_u := Metric.tendstoUniformlyOn_iff.mp hf
  have hg_u := Metric.tendstoUniformlyOn_iff.mp hg
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hε1 : 0 < ε / (2 * (Cg' + 1)) := by positivity
  have hε2 : 0 < ε / (2 * (Cf' + 1)) := by positivity
  filter_upwards [hf_u (ε / (2 * (Cg' + 1))) hε1, hg_u (ε / (2 * (Cf' + 1))) hε2,
      hg_u 1 (by norm_num)] with n hfn hgn hgn1
  intro y hy
  have hfn_y : |f n y - f' y| < ε / (2 * (Cg' + 1)) := by
    simpa [Real.dist_eq, abs_sub_comm] using hfn y hy
  have hgn_y : |g n y - g' y| < ε / (2 * (Cf' + 1)) := by
    simpa [Real.dist_eq, abs_sub_comm] using hgn y hy
  have hgn_bound : |g n y| ≤ Cg' + 1 := by
    have h1 : |g n y - g' y| < 1 := by
      simpa [Real.dist_eq, abs_sub_comm] using hgn1 y hy
    calc
      |g n y| = |(g n y - g' y) + g' y| := by ring_nf
      _ ≤ |g n y - g' y| + |g' y| := abs_add_le _ _
      _ ≤ 1 + Cg' := add_le_add h1.le (hCg' y hy)
      _ = Cg' + 1 := by ring
  have hdiff : f n y * g n y - f' y * g' y =
      (f n y - f' y) * g n y + f' y * (g n y - g' y) := by ring
  rw [Real.dist_eq, abs_sub_comm, hdiff]
  have hCg_pos : 0 < Cg' + 1 := by linarith
  have hCf_pos : 0 < Cf' + 1 := by linarith
  have hfirst : |(f n y - f' y) * g n y| ≤ ε / 2 := by
    rw [abs_mul]
    calc
      |f n y - f' y| * |g n y| ≤ (ε / (2 * (Cg' + 1))) * (Cg' + 1) :=
        mul_le_mul hfn_y.le hgn_bound (abs_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hCg_pos.ne']
  have hsecond : |f' y * (g n y - g' y)| < ε / 2 := by
    rw [abs_mul]
    calc
      |f' y| * |g n y - g' y| ≤ Cf' * (ε / (2 * (Cf' + 1))) :=
        mul_le_mul (hCf' y hy) hgn_y.le (abs_nonneg _) hCf'_nonneg
      _ = (ε / 2) * (Cf' / (Cf' + 1)) := by field_simp [hCf_pos.ne']
      _ < (ε / 2) * 1 := by
        apply mul_lt_mul_of_pos_left
        · rw [div_lt_one hCf_pos]
          linarith
        · linarith
      _ = ε / 2 := by ring
  calc
    |(f n y - f' y) * g n y + f' y * (g n y - g' y)|
        ≤ |(f n y - f' y) * g n y| + |f' y * (g n y - g' y)| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hfirst hsecond
    _ = ε := by ring

private lemma freeAndBridges_tendstoUniformlyOn_div
    {A B : ℕ → ℝ → ℝ} {A' B' : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hA : TendstoUniformlyOn A A' atTop K) (hB : TendstoUniformlyOn B B' atTop K)
    (hA' : Continuous A') (hB' : Continuous B')
    (hB'pos : ∀ y ∈ K, 0 < B' y) :
    TendstoUniformlyOn (fun n y => A n y / B n y) (fun y => A' y / B' y) atTop K := by
  obtain ⟨m, hmpos, hm⟩ :=
    hK.exists_forall_le' hB'.continuousOn (a := (0 : ℝ)) (fun y hy => hB'pos y hy)
  obtain ⟨CA, hCA⟩ := hK.exists_bound_of_continuousOn hA'.continuousOn
  let C : ℝ := max CA 0
  have hCnonneg : 0 ≤ C := le_max_right _ _
  have hC : ∀ y ∈ K, |A' y| ≤ C := fun y hy => (hCA y hy).trans (le_max_left _ _)
  have hA_u := Metric.tendstoUniformlyOn_iff.mp hA
  have hB_u := Metric.tendstoUniformlyOn_iff.mp hB
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let δ1 : ℝ := ε * m / 4
  let δ2 : ℝ := ε * m ^ 2 / (4 * (C + 1))
  have hδ1 : 0 < δ1 := by positivity
  have hδ2 : 0 < δ2 := by positivity
  filter_upwards [hA_u δ1 hδ1, hB_u δ2 hδ2, hB_u (m / 2) (by linarith)] with n hAn hBn hBn2
  intro y hy
  have hAn_y : |A n y - A' y| < δ1 := by
    simpa [Real.dist_eq, abs_sub_comm] using hAn y hy
  have hBn_y : |B n y - B' y| < δ2 := by
    simpa [Real.dist_eq, abs_sub_comm] using hBn y hy
  have hBn_m : m / 2 ≤ B n y := by
    have h2 : |B' y - B n y| < m / 2 := by
      simpa [Real.dist_eq] using hBn2 y hy
    have hle : B' y - B n y ≤ |B' y - B n y| := le_abs_self _
    have hB'ge : m ≤ B' y := hm y hy
    linarith
  have hBn_pos : 0 < B n y := by linarith
  have hB'pos_y : 0 < B' y := hB'pos y hy
  have hdiff : A n y / B n y - A' y / B' y =
      (A n y - A' y) / B n y + A' y * (B' y - B n y) / (B n y * B' y) := by
    field_simp [hBn_pos.ne', hB'pos_y.ne']
    ring
  rw [Real.dist_eq, abs_sub_comm, hdiff]
  have habs1 : |(A n y - A' y) / B n y| ≤ δ1 / (m / 2) := by
    rw [abs_div, abs_of_pos hBn_pos]
    exact div_le_div₀ hδ1.le hAn_y.le (by linarith) hBn_m
  have habs2 : |A' y * (B' y - B n y) / (B n y * B' y)| ≤ C * δ2 / ((m / 2) * m) := by
    have hB'ge : m ≤ B' y := hm y hy
    have hdenpos : 0 < B n y * B' y := mul_pos hBn_pos hB'pos_y
    have hnumpos : 0 ≤ C * δ2 := mul_nonneg hCnonneg hδ2.le
    have hnum_le : |A' y| * |B' y - B n y| ≤ C * δ2 :=
      mul_le_mul (hC y hy) (by rw [abs_sub_comm]; exact hBn_y.le) (abs_nonneg _) hCnonneg
    have hden_le : (m / 2) * m ≤ B n y * B' y :=
      mul_le_mul hBn_m hB'ge (by linarith) hBn_pos.le
    rw [abs_div, abs_mul, abs_of_pos hdenpos]
    exact div_le_div₀ hnumpos hnum_le (mul_pos (by linarith : 0 < m / 2) hmpos) hden_le
  calc
    |(A n y - A' y) / B n y + A' y * (B' y - B n y) / (B n y * B' y)|
        ≤ |(A n y - A' y) / B n y| + |A' y * (B' y - B n y) / (B n y * B' y)| :=
      abs_add_le _ _
    _ ≤ δ1 / (m / 2) + C * δ2 / ((m / 2) * m) := add_le_add habs1 habs2
    _ < ε := by
      have h1 : δ1 / (m / 2) = ε / 2 := by
        dsimp only [δ1]
        field_simp [hmpos.ne']
        ring
      have h2 : C * δ2 / ((m / 2) * m) = (ε / 2) * (C / (C + 1)) := by
        dsimp only [δ2]
        field_simp [hmpos.ne', (by linarith : C + 1 ≠ 0)]
        ring
      have h3 : (ε / 2) * (C / (C + 1)) < ε / 2 := by
        have hratio : C / (C + 1) < 1 := by
          rw [div_lt_one (by linarith : 0 < C + 1)]
          linarith
        exact mul_lt_of_lt_one_right (by linarith) hratio
      linarith

private lemma freeAndBridges_tendstoLocallyUniformly_mul
    {A B : ℕ → ℝ → ℝ} {A' B' : ℝ → ℝ}
    (hA : TendstoLocallyUniformly A A' atTop)
    (hB : TendstoLocallyUniformly B B' atTop)
    (hA' : Continuous A') (hB' : Continuous B') :
    TendstoLocallyUniformly (fun n y => A n y * B n y) (fun y => A' y * B' y) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have hAK := (tendstoLocallyUniformly_iff_forall_isCompact.mp hA) K hK
  have hBK := (tendstoLocallyUniformly_iff_forall_isCompact.mp hB) K hK
  exact freeAndBridges_tendstoUniformlyOn_mul hK hAK hBK hA' hB'

private lemma freeAndBridges_tendstoLocallyUniformly_div
    {A B : ℕ → ℝ → ℝ} {A' B' : ℝ → ℝ}
    (hA : TendstoLocallyUniformly A A' atTop)
    (hB : TendstoLocallyUniformly B B' atTop)
    (hA' : Continuous A') (hB' : Continuous B')
    (hB'pos : ∀ y, 0 < B' y) :
    TendstoLocallyUniformly (fun n y => A n y / B n y) (fun y => A' y / B' y) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  have hAK := (tendstoLocallyUniformly_iff_forall_isCompact.mp hA) K hK
  have hBK := (tendstoLocallyUniformly_iff_forall_isCompact.mp hB) K hK
  exact freeAndBridges_tendstoUniformlyOn_div hK hAK hBK hA' hB' (fun y _ => hB'pos y)

private lemma freeAndBridges_dense_Iio_one : Dense {t : I | (t : ℝ) < 1} := by
  rw [Metric.dense_iff]
  intro x ε hε
  by_cases hx : (x : ℝ) < 1
  · refine ⟨x, ?_⟩
    constructor
    · simpa [Metric.mem_ball] using hε
    · exact hx
  · have hx1 : (x : ℝ) = 1 := le_antisymm x.2.2 (le_of_not_gt hx)
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδpos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδle1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
    let y : I := ⟨1 - δ, by linarith, by linarith⟩
    refine ⟨y, ?_⟩
    constructor
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, hx1]
      have hsub : (1 - δ) - 1 = -δ := by ring
      rw [hsub, abs_neg, abs_of_pos hδpos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    · show (1 - δ : ℝ) < 1
      linarith

private def freeAndBridges_oneSub (a : I) : ℝ≥0 := ⟨(a : ℝ), a.2.1⟩

private lemma freeAndBridges_oneSub_lt_one {a : I} (ha : (a : ℝ) < 1) :
    freeAndBridges_oneSub a < 1 := by
  change (a : ℝ) < (1 : ℝ)
  exact ha

private lemma freeAndBridges_oneSub_pos {a : I} (ha : 0 < (a : ℝ)) :
    (0 : ℝ≥0) < freeAndBridges_oneSub a := by
  change (0 : ℝ) < (a : ℝ)
  exact ha

private lemma freeAndBridges_one_sub_oneSub_pos {a : I} (ha : (a : ℝ) < 1) :
    (0 : ℝ≥0) < 1 - freeAndBridges_oneSub a := by
  rw [tsub_pos_iff_lt]
  exact freeAndBridges_oneSub_lt_one ha

private lemma freeAndBridges_process_prefix_weight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) (a : I) (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1) :
    let Y1 : Ω → D 1 ℝ := fun ω => DLoc.restrict 1 (X ω)
    (P.map Y1).map (stop (a : ℝ)) =
      (Q.withDensity (fun f : D 1 ℝ => ENNReal.ofReal
        (transitionDensity X P 1 0 /
          transitionDensity X P (1 - freeAndBridges_oneSub a) (-(f a))))).map
        (stop (a : ℝ)) := by
  classical
  intro Y1
  let aNN : ℝ≥0 := freeAndBridges_oneSub a
  have haNN_lt_real : (aNN : ℝ) < 1 := ha1
  have haNN_lt : aNN < 1 := freeAndBridges_oneSub_lt_one ha1
  have haNN_pos : (0 : ℝ≥0) < aNN := freeAndBridges_oneSub_pos ha0
  have h1a_pos : (0 : ℝ≥0) < 1 - aNN := freeAndBridges_one_sub_oneSub_pos ha1
  have h1_pos : (0 : ℝ≥0) < 1 := by norm_num
  let Y : Ω → D (aNN : ℝ) ℝ := fun ω => DLoc.restrict aNN (X ω)
  let e : Set.Icc (0 : ℝ) (aNN : ℝ) := ⟨(aNN : ℝ), aNN.2, le_rfl⟩
  let u : D (aNN : ℝ) ℝ → ℝ := fun g =>
    transitionDensity X P (1 - aNN) (-(g e)) / transitionDensity X P 1 0
  let F : D (aNN : ℝ) ℝ → ENNReal := fun g =>
    ENNReal.ofReal (transitionDensity X P 1 0 /
      transitionDensity X P (1 - aNN) (-(g e)))
  let G : D 1 ℝ → ENNReal := fun f =>
    ENNReal.ofReal (transitionDensity X P 1 0 /
      transitionDensity X P (1 - aNN) (-(f a)))
  have hY_meas : Measurable Y := (DLoc.measurable_restrict aNN).comp hX.measurable
  have hY1_meas : Measurable Y1 := (DLoc.measurable_restrict 1).comp hX.measurable
  have heval_Da : Measurable (fun g : D (aNN : ℝ) ℝ => g e) :=
    measurable_eval (T := (aNN : ℝ)) (E := ℝ) e
  have hu_meas : Measurable u :=
    ((continuous_transitionDensity hint h1a_pos).measurable.comp
      (measurable_neg.comp heval_Da)).div_const _
  have hu_pos : ∀ g, 0 < u g := by
    intro g
    exact div_pos (transitionDensity_pos hT hX hint h1a_pos (-(g e)))
      (transitionDensity_pos hT hX hint h1_pos 0)
  have hw_cont : Continuous (fun y : ℝ => transitionDensity X P 1 0 /
      transitionDensity X P (1 - aNN) (-y)) :=
    continuous_const.div
      ((continuous_transitionDensity hint h1a_pos).comp continuous_neg)
      (fun y => (transitionDensity_pos hT hX hint h1a_pos (-y)).ne')
  have hG_meas : Measurable G := by
    have heval : Measurable (fun f : D 1 ℝ => f a) := measurable_eval (T := 1) (E := ℝ) a
    exact ENNReal.measurable_ofReal.comp (hw_cont.measurable.comp heval)
  have hQ_a : Q.map (restrict haNN_lt_real.le) =
      (P.map Y).withDensity (fun g : D (aNN : ℝ) ℝ => ENNReal.ofReal (u g)) := by
    have hpref := hQ.prefix_law aNN haNN_lt_real haNN_pos
    have hcomp : (fun ω => ENNReal.ofReal
          (transitionDensity X P (1 - aNN) (-DLoc.eval aNN (X ω)) /
            transitionDensity X P 1 0)) =
        (fun g : D (aNN : ℝ) ℝ => ENNReal.ofReal (u g)) ∘ Y := by
      funext ω
      rfl
    rw [hpref, hcomp]
    exact freeAndBridges_map_withDensity_comp P Y hY_meas
      (fun g : D (aNN : ℝ) ℝ => ENNReal.ofReal (u g))
      (ENNReal.measurable_ofReal.comp hu_meas)
  have hP_a : P.map Y = (Q.map (restrict haNN_lt_real.le)).withDensity F := by
    have hinv := freeAndBridges_density_inv (μ := P.map Y) hu_meas hu_pos
    rw [← hQ_a] at hinv
    have hfun : (fun g : D (aNN : ℝ) ℝ => ENNReal.ofReal ((u g)⁻¹)) = F := by
      funext g
      simp only [u, F, inv_div]
    rwa [hfun] at hinv
  have hR_a : (P.map Y1).map (restrict haNN_lt_real.le) = P.map Y := by
    rw [Measure.map_map (measurable_restrict haNN_lt_real.le) hY1_meas]
    rfl
  have hFG : ∀ g : D (aNN : ℝ) ℝ, G (extendConst aNN.2 haNN_lt_real.le g) = F g := by
    intro g
    have he : (extendConst aNN.2 haNN_lt_real.le g) a = g e := by
      apply congrArg g
      apply Subtype.ext
      change min (a : ℝ) (aNN : ℝ) = (aNN : ℝ)
      rw [show (a : ℝ) = (aNN : ℝ) from rfl, min_self]
    simp only [G, F, he]
  have hGstop : ∀ f : D 1 ℝ, G (stop (a : ℝ) f) = G f := by
    intro f
    have he : (stop (a : ℝ) f) a = f a := by
      apply congrArg f
      apply Subtype.ext
      change max 0 (min (a : ℝ) (a : ℝ)) = (a : ℝ)
      rw [min_self, max_eq_right a.2.1]
    simp only [G, he]
  have hglue : (P.map Y1).map (restrict haNN_lt_real.le) =
      (Q.map (restrict haNN_lt_real.le)).withDensity F := by
    rw [hR_a, hP_a]
  have hres := freeAndBridges_stop_density_glue aNN.2 haNN_lt_real.le hG_meas hFG hGstop hglue
  simpa only [G, aNN, freeAndBridges_oneSub] using hres

private lemma freeAndBridges_bridgeTo_prefix_weight
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : Ω → DLoc} {Q R : Measure (D 1 ℝ)} {x : ℝ}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    (hQ : IsBridgeLaw X P Q) (hR : IsBridgeLawTo X P x R)
    (a : I) (ha0 : 0 < (a : ℝ)) (ha1 : (a : ℝ) < 1) :
    R.map (stop (a : ℝ)) =
      (Q.withDensity (fun f : D 1 ℝ => ENNReal.ofReal
        (transitionDensity X P (1 - freeAndBridges_oneSub a) (x - f a) *
            transitionDensity X P 1 0 /
          (transitionDensity X P (1 - freeAndBridges_oneSub a) (-(f a)) *
            transitionDensity X P 1 x)))).map (stop (a : ℝ)) := by
  classical
  let aNN : ℝ≥0 := freeAndBridges_oneSub a
  have haNN_lt_real : (aNN : ℝ) < 1 := ha1
  have haNN_lt : aNN < 1 := freeAndBridges_oneSub_lt_one ha1
  have haNN_pos : (0 : ℝ≥0) < aNN := freeAndBridges_oneSub_pos ha0
  have h1a_pos : (0 : ℝ≥0) < 1 - aNN := freeAndBridges_one_sub_oneSub_pos ha1
  have h1_pos : (0 : ℝ≥0) < 1 := by norm_num
  let Y : Ω → D (aNN : ℝ) ℝ := fun ω => DLoc.restrict aNN (X ω)
  let e : Set.Icc (0 : ℝ) (aNN : ℝ) := ⟨(aNN : ℝ), aNN.2, le_rfl⟩
  let u : D (aNN : ℝ) ℝ → ℝ := fun g =>
    transitionDensity X P (1 - aNN) (-(g e)) / transitionDensity X P 1 0
  let v : D (aNN : ℝ) ℝ → ℝ := fun g =>
    transitionDensity X P (1 - aNN) (x - g e) / transitionDensity X P 1 x
  let F : D (aNN : ℝ) ℝ → ENNReal := fun g =>
    ENNReal.ofReal (transitionDensity X P (1 - aNN) (x - g e) *
        transitionDensity X P 1 0 /
      (transitionDensity X P (1 - aNN) (-(g e)) * transitionDensity X P 1 x))
  let G : D 1 ℝ → ENNReal := fun f =>
    ENNReal.ofReal (transitionDensity X P (1 - aNN) (x - f a) *
        transitionDensity X P 1 0 /
      (transitionDensity X P (1 - aNN) (-(f a)) * transitionDensity X P 1 x))
  have hY_meas : Measurable Y := (DLoc.measurable_restrict aNN).comp hX.measurable
  have heval_Da : Measurable (fun g : D (aNN : ℝ) ℝ => g e) :=
    measurable_eval (T := (aNN : ℝ)) (E := ℝ) e
  have hu_meas : Measurable u :=
    ((continuous_transitionDensity hint h1a_pos).measurable.comp
      (measurable_neg.comp heval_Da)).div_const _
  have hv_meas : Measurable v :=
    ((continuous_transitionDensity hint h1a_pos).measurable.comp
      (measurable_const.sub heval_Da)).div_const _
  have hu_pos : ∀ g, 0 < u g := by
    intro g
    exact div_pos (transitionDensity_pos hT hX hint h1a_pos (-(g e)))
      (transitionDensity_pos hT hX hint h1_pos 0)
  have hQ_a : Q.map (restrict haNN_lt_real.le) =
      (P.map Y).withDensity (fun g : D (aNN : ℝ) ℝ => ENNReal.ofReal (u g)) := by
    have hpref := hQ.prefix_law aNN haNN_lt_real haNN_pos
    have hcomp : (fun ω => ENNReal.ofReal
          (transitionDensity X P (1 - aNN) (-DLoc.eval aNN (X ω)) /
            transitionDensity X P 1 0)) =
        (fun g : D (aNN : ℝ) ℝ => ENNReal.ofReal (u g)) ∘ Y := by
      funext ω
      rfl
    rw [hpref, hcomp]
    exact freeAndBridges_map_withDensity_comp P Y hY_meas
      (fun g : D (aNN : ℝ) ℝ => ENNReal.ofReal (u g))
      (ENNReal.measurable_ofReal.comp hu_meas)
  have hR_a : R.map (restrict haNN_lt_real.le) =
      (P.map Y).withDensity (fun g : D (aNN : ℝ) ℝ => ENNReal.ofReal (v g)) := by
    have hpref := hR.prefix_law aNN haNN_lt_real haNN_pos
    have hcomp : (fun ω => ENNReal.ofReal
          (transitionDensity X P (1 - aNN) (x - DLoc.eval aNN (X ω)) /
            transitionDensity X P 1 x)) =
        (fun g : D (aNN : ℝ) ℝ => ENNReal.ofReal (v g)) ∘ Y := by
      funext ω
      rfl
    rw [hpref, hcomp]
    exact freeAndBridges_map_withDensity_comp P Y hY_meas
      (fun g : D (aNN : ℝ) ℝ => ENNReal.ofReal (v g))
      (ENNReal.measurable_ofReal.comp hv_meas)
  have hR_ratio : R.map (restrict haNN_lt_real.le) =
      (Q.map (restrict haNN_lt_real.le)).withDensity F := by
    have hratio := freeAndBridges_density_ratio (μ := P.map Y) hu_meas hv_meas hu_pos
    rw [← hR_a, ← hQ_a] at hratio
    have hfun : (fun g : D (aNN : ℝ) ℝ => ENNReal.ofReal (v g / u g)) = F := by
      funext g
      simp only [F, v, u]
      congr 1
      field_simp [(transitionDensity_pos hT hX hint h1a_pos (x - g e)).ne',
        (transitionDensity_pos hT hX hint h1a_pos (-(g e))).ne',
        (transitionDensity_pos hT hX hint h1_pos 0).ne',
        (transitionDensity_pos hT hX hint h1_pos x).ne']
    rwa [hfun] at hratio
  have hw_cont : Continuous (fun y : ℝ =>
      transitionDensity X P (1 - aNN) (x - y) * transitionDensity X P 1 0 /
        (transitionDensity X P (1 - aNN) (-y) * transitionDensity X P 1 x)) := by
    have hnum : Continuous (fun y : ℝ =>
        transitionDensity X P (1 - aNN) (x - y) * transitionDensity X P 1 0) :=
      ((continuous_transitionDensity hint h1a_pos).comp
        (continuous_const.sub continuous_id)).mul continuous_const
    have hden : Continuous (fun y : ℝ =>
        transitionDensity X P (1 - aNN) (-y) * transitionDensity X P 1 x) :=
      ((continuous_transitionDensity hint h1a_pos).comp continuous_neg).mul continuous_const
    exact hnum.div hden (fun y => (mul_pos
      (transitionDensity_pos hT hX hint h1a_pos (-y))
      (transitionDensity_pos hT hX hint h1_pos x)).ne')
  have hG_meas : Measurable G := by
    have heval : Measurable (fun f : D 1 ℝ => f a) := measurable_eval (T := 1) (E := ℝ) a
    exact ENNReal.measurable_ofReal.comp (hw_cont.measurable.comp heval)
  have hFG : ∀ g : D (aNN : ℝ) ℝ, G (extendConst aNN.2 haNN_lt_real.le g) = F g := by
    intro g
    have he : (extendConst aNN.2 haNN_lt_real.le g) a = g e := by
      apply congrArg g
      apply Subtype.ext
      change min (a : ℝ) (aNN : ℝ) = (aNN : ℝ)
      rw [show (a : ℝ) = (aNN : ℝ) from rfl, min_self]
    simp only [G, F, he]
  have hGstop : ∀ f : D 1 ℝ, G (stop (a : ℝ) f) = G f := by
    intro f
    have he : (stop (a : ℝ) f) a = f a := by
      apply congrArg f
      apply Subtype.ext
      change max 0 (min (a : ℝ) (a : ℝ)) = (a : ℝ)
      rw [min_self, max_eq_right a.2.1]
    simp only [G, he]
  have hglue : R.map (restrict haNN_lt_real.le) =
      (Q.map (restrict haNN_lt_real.le)).withDensity F := hR_ratio
  have hres := freeAndBridges_stop_density_glue aNN.2 haNN_lt_real.le hG_meas hFG hGstop hglue
  simpa only [G, aNN, freeAndBridges_oneSub] using hres

private lemma freeAndBridges_process_weights_locallyUniform
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → DLoc}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T' : LevyTriple} {X' : Ω' → DLoc}
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    (a : I) (ha1 : (a : ℝ) < 1) :
    TendstoLocallyUniformly
      (fun n y => transitionDensity (X n) (P n) 1 0 /
        transitionDensity (X n) (P n) (1 - freeAndBridges_oneSub a) (-y))
      (fun y => transitionDensity X' P' 1 0 /
        transitionDensity X' P' (1 - freeAndBridges_oneSub a) (-y)) atTop := by
  have ha_pos : (0 : ℝ≥0) < 1 - freeAndBridges_oneSub a := freeAndBridges_one_sub_oneSub_pos ha1
  have h1_pos : (0 : ℝ≥0) < 1 := by norm_num
  have hA : TendstoLocallyUniformly
      (fun n (_ : ℝ) => transitionDensity (X n) (P n) 1 0)
      (fun (_ : ℝ) => transitionDensity X' P' 1 0) atTop :=
    (freeAndBridges_tendstoUniformly_const ((hconv 1 h1_pos).tendsto_at 0)).tendstoLocallyUniformly
  have hB : TendstoLocallyUniformly
      (fun n y => transitionDensity (X n) (P n) (1 - freeAndBridges_oneSub a) (-y))
      (fun y => transitionDensity X' P' (1 - freeAndBridges_oneSub a) (-y)) atTop :=
    ((hconv (1 - freeAndBridges_oneSub a) ha_pos).comp (fun y : ℝ => -y)).tendstoLocallyUniformly
  have hA' : Continuous (fun (_ : ℝ) => transitionDensity X' P' 1 0) := continuous_const
  have hB' : Continuous (fun y : ℝ => transitionDensity X' P' (1 - freeAndBridges_oneSub a) (-y)) :=
    (continuous_transitionDensity hint' ha_pos).comp continuous_neg
  have hB'pos : ∀ y : ℝ, 0 < transitionDensity X' P' (1 - freeAndBridges_oneSub a) (-y) :=
    fun y => transitionDensity_pos hT' hX' hint' ha_pos (-y)
  exact freeAndBridges_tendstoLocallyUniformly_div hA hB hA' hB' hB'pos

private lemma freeAndBridges_bridgeTo_weights_locallyUniform
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → DLoc}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T' : LevyTriple} {X' : Ω' → DLoc}
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    (x : ℝ) (a : I) (ha1 : (a : ℝ) < 1) :
    TendstoLocallyUniformly
      (fun n y => transitionDensity (X n) (P n) (1 - freeAndBridges_oneSub a) (x - y) *
          transitionDensity (X n) (P n) 1 0 /
        (transitionDensity (X n) (P n) (1 - freeAndBridges_oneSub a) (-y) *
          transitionDensity (X n) (P n) 1 x))
      (fun y => transitionDensity X' P' (1 - freeAndBridges_oneSub a) (x - y) *
          transitionDensity X' P' 1 0 /
        (transitionDensity X' P' (1 - freeAndBridges_oneSub a) (-y) *
          transitionDensity X' P' 1 x)) atTop := by
  have ha_pos : (0 : ℝ≥0) < 1 - freeAndBridges_oneSub a := freeAndBridges_one_sub_oneSub_pos ha1
  have h1_pos : (0 : ℝ≥0) < 1 := by norm_num
  have hA1 : TendstoLocallyUniformly
      (fun n y => transitionDensity (X n) (P n) (1 - freeAndBridges_oneSub a) (x - y))
      (fun y => transitionDensity X' P' (1 - freeAndBridges_oneSub a) (x - y)) atTop :=
    ((hconv (1 - freeAndBridges_oneSub a) ha_pos).comp (fun y : ℝ => x - y)).tendstoLocallyUniformly
  have hA2 : TendstoLocallyUniformly
      (fun n (_ : ℝ) => transitionDensity (X n) (P n) 1 0)
      (fun (_ : ℝ) => transitionDensity X' P' 1 0) atTop :=
    (freeAndBridges_tendstoUniformly_const ((hconv 1 h1_pos).tendsto_at 0)).tendstoLocallyUniformly
  have hA1' : Continuous (fun y : ℝ =>
      transitionDensity X' P' (1 - freeAndBridges_oneSub a) (x - y)) :=
    (continuous_transitionDensity hint' ha_pos).comp (continuous_const.sub continuous_id)
  have hA2' : Continuous (fun (_ : ℝ) => transitionDensity X' P' 1 0) := continuous_const
  have hA := freeAndBridges_tendstoLocallyUniformly_mul hA1 hA2 hA1' hA2'
  have hB1 : TendstoLocallyUniformly
      (fun n y => transitionDensity (X n) (P n) (1 - freeAndBridges_oneSub a) (-y))
      (fun y => transitionDensity X' P' (1 - freeAndBridges_oneSub a) (-y)) atTop :=
    ((hconv (1 - freeAndBridges_oneSub a) ha_pos).comp (fun y : ℝ => -y)).tendstoLocallyUniformly
  have hB2 : TendstoLocallyUniformly
      (fun n (_ : ℝ) => transitionDensity (X n) (P n) 1 x)
      (fun (_ : ℝ) => transitionDensity X' P' 1 x) atTop :=
    (freeAndBridges_tendstoUniformly_const ((hconv 1 h1_pos).tendsto_at x)).tendstoLocallyUniformly
  have hB1' : Continuous (fun y : ℝ =>
      transitionDensity X' P' (1 - freeAndBridges_oneSub a) (-y)) :=
    (continuous_transitionDensity hint' ha_pos).comp continuous_neg
  have hB2' : Continuous (fun (_ : ℝ) => transitionDensity X' P' 1 x) := continuous_const
  have hB := freeAndBridges_tendstoLocallyUniformly_mul hB1 hB2 hB1' hB2'
  have hA' : Continuous (fun y : ℝ =>
      transitionDensity X' P' (1 - freeAndBridges_oneSub a) (x - y) *
        transitionDensity X' P' 1 0) := hA1'.mul hA2'
  have hB' : Continuous (fun y : ℝ =>
      transitionDensity X' P' (1 - freeAndBridges_oneSub a) (-y) *
        transitionDensity X' P' 1 x) := hB1'.mul hB2'
  have hB'pos : ∀ y : ℝ,
      0 < transitionDensity X' P' (1 - freeAndBridges_oneSub a) (-y) *
        transitionDensity X' P' 1 x :=
    fun y => mul_pos (transitionDensity_pos hT' hX' hint' ha_pos (-y))
      (transitionDensity_pos hT' hX' hint' h1_pos x)
  exact freeAndBridges_tendstoLocallyUniformly_div hA hB hA' hB' hB'pos

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}

set_option linter.unusedSectionVars false in
/-- If the codes of the bridges to `0` converge, the labelled looptrees of the processes on `[0,1]`
converge in law. -/
theorem labelledLooptreesConverge_process (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    {Q : ℕ → Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)] {Q' : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q'] (hQ : ∀ n, IsBridgeLaw (X n) (P n) (Q n)) (hQ' : IsBridgeLaw X' P' Q')
    (hcodes : CodesConverge univ Q Q') :
    LabelledLooptreesConverge atTop (fun n => (P n).map fun ω => DLoc.restrict 1 (X n ω))
      (P'.map fun ω => DLoc.restrict 1 (X' ω)) := by
  classical
  let Y : ∀ n, Ω n → D 1 ℝ := fun n ω => DLoc.restrict 1 (X n ω)
  let Y' : Ω' → D 1 ℝ := fun ω => DLoc.restrict 1 (X' ω)
  let R : ℕ → Measure (D 1 ℝ) := fun n => (P n).map (Y n)
  let R' : Measure (D 1 ℝ) := P'.map Y'
  have hYmeas : ∀ n, Measurable (Y n) :=
    fun n => (DLoc.measurable_restrict 1).comp (hX n).measurable
  have hY'meas : Measurable Y' := (DLoc.measurable_restrict 1).comp hX'.measurable
  have hRprob : ∀ n, IsProbabilityMeasure (R n) := fun _ => inferInstance
  have hR'prob : IsProbabilityMeasure R' := inferInstance
  have hjR : ∀ n, ∀ᵐ f ∂R n, NoNegJump f := by
    intro n
    rw [show R n = (P n).map (Y n) from rfl, ae_map_iff (hYmeas n).aemeasurable measurableSet_noNegJump]
    exact IsLevyProcess.ae_noNegJump (hT n) (hX n)
  have hjR' : ∀ᵐ f ∂R', NoNegJump f := by
    rw [show R' = P'.map Y' from rfl, ae_map_iff hY'meas.aemeasurable measurableSet_noNegJump]
    exact IsLevyProcess.ae_noNegJump hT' hX'
  have hjQ : ∀ n, ∀ᵐ f ∂Q n, NoNegJump f := fun n =>
    (freeAndBridges_isBridgeLawTo_zero (hQ n)).ae_noNegJump (hT n) (hX n) (hint n)
  have hjQ' : ∀ᵐ f ∂Q', NoNegJump f :=
    (freeAndBridges_isBridgeLawTo_zero hQ').ae_noNegJump hT' hX' hint'
  have hRconv : TendstoInDistribution (fun _ f => f) atTop (fun f => f) R R' := by
    have hYconv : TendstoInDistribution Y atTop Y' P P' :=
      tendstoInDistribution_restrict hT hX hint hT' hX' hint' hconv 1
        (by norm_num : (0 : ℝ≥0) < 1)
    exact freeAndBridges_tendstoInDistribution_map hYconv
  let w : I → ℕ → ℝ → ℝ := fun a n y =>
    transitionDensity (X n) (P n) 1 0 /
      transitionDensity (X n) (P n) (1 - freeAndBridges_oneSub a) (-y)
  let w' : I → ℝ → ℝ := fun a y =>
    transitionDensity X' P' 1 0 /
      transitionDensity X' P' (1 - freeAndBridges_oneSub a) (-y)
  have hw : ∀ a, 0 < a → a < 1 → ∀ n, Continuous (w a n) := by
    intro a ha0 ha1 n
    have h1a_pos : (0 : ℝ≥0) < 1 - freeAndBridges_oneSub a :=
      freeAndBridges_one_sub_oneSub_pos ha1
    exact continuous_const.div
      ((continuous_transitionDensity (hint n) h1a_pos).comp continuous_neg)
      (fun y => (transitionDensity_pos (hT n) (hX n) (hint n) h1a_pos (-y)).ne')
  have hw0 : ∀ a, 0 < a → a < 1 → ∀ n y, 0 ≤ w a n y := by
    intro a ha0 ha1 n y
    have h1a_pos : (0 : ℝ≥0) < 1 - freeAndBridges_oneSub a :=
      freeAndBridges_one_sub_oneSub_pos ha1
    have h1_pos : (0 : ℝ≥0) < 1 := by norm_num
    simpa only [w] using div_nonneg
      (transitionDensity_nonneg (hX n) (hint n) h1_pos 0)
      (transitionDensity_pos (hT n) (hX n) (hint n) h1a_pos (-y)).le
  have hloc : ∀ a, 0 < a → a < 1 → TendstoLocallyUniformly (w a) (w' a) atTop := by
    intro a ha0 ha1
    simpa only [w, w'] using
      freeAndBridges_process_weights_locallyUniform hT' hX' hint' hconv a ha1
  have hlaw : ∀ a : I, 0 < a → a < 1 → ∀ n, (R n).map (stop (a : ℝ)) =
      ((Q n).withDensity fun f => ENNReal.ofReal (w a n (f a))).map (stop (a : ℝ)) := by
    intro a ha0 ha1 n
    simpa only [R, Y, w] using
      freeAndBridges_process_prefix_weight (hT n) (hX n) (hint n) (hQ n) a ha0 ha1
  have hlaw' : ∀ a : I, 0 < a → a < 1 → R'.map (stop (a : ℝ)) =
      (Q'.withDensity fun f => ENNReal.ofReal (w' a (f a))).map (stop (a : ℝ)) := by
    intro a ha0 ha1
    simpa only [R', Y', w'] using
      freeAndBridges_process_prefix_weight hT' hX' hint' hQ' a ha0 ha1
  have hcodes' : CodesConverge {t : I | t < 1} R R' :=
    CodesConverge.of_weight (Q := Q) (R := R) (Q' := Q') (R' := R')
      hcodes hjQ hjQ' hjR hjR' hRconv hw hw0 hloc hlaw hlaw'
  obtain ⟨K, hKpos, hK⟩ :=
    exists_forall_measure_not_oscCover_process_le hT hX hint hT' hX' hint' hconv
  have hcover : ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ 1 → ∀ m : ℕ, 0 < m →
      R n {f | ¬ OscCover f r (2 * m + 4)} ≤ ENNReal.ofReal (K / (m * r ^ 2)) := by
    intro n r hr hr1 m hm
    have hmeasSet : MeasurableSet {f : D 1 ℝ | ¬ OscCover f r (2 * m + 4)} :=
      (measurableSet_oscCover (by norm_num : (0 : ℝ) < 1) r (2 * m + 4)).compl
    rw [show R n = (P n).map (Y n) from rfl, Measure.map_apply (hYmeas n) hmeasSet]
    have hset : (Y n) ⁻¹' {f : D 1 ℝ | ¬ OscCover f r (2 * m + 4)} =
        {ω | ¬ OscCover (DLoc.restrict 1 (X n ω)) r (2 * m + 4)} := by
      ext ω
      rfl
    rw [hset]
    exact hK n r hr hr1 m hm
  exact labelledLooptreesConverge_of_codes hjR hjR' hcover freeAndBridges_dense_Iio_one hcodes'

set_option linter.unusedSectionVars false in
/-- If the codes of the bridges to `0` converge, the labelled looptrees of the bridges to `x` converge in
law. -/
theorem labelledLooptreesConverge_bridgeTo (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n)) (hint : ∀ n, HasIntegrableCharFun (X n) (P n))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    {Q : ℕ → Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)] {Q' : Measure (D 1 ℝ)}
    [IsProbabilityMeasure Q'] (hQ : ∀ n, IsBridgeLaw (X n) (P n) (Q n)) (hQ' : IsBridgeLaw X' P' Q')
    (hcodes : CodesConverge univ Q Q') (x : ℝ) {R : ℕ → Measure (D 1 ℝ)} {R' : Measure (D 1 ℝ)}
    (hR : ∀ n, IsBridgeLawTo (X n) (P n) x (R n)) (hR' : IsBridgeLawTo X' P' x R') :
    LabelledLooptreesConverge atTop R R' := by
  classical
  have hRprob : ∀ n, IsProbabilityMeasure (R n) := fun n => (hR n).isProbabilityMeasure
  have hR'prob : IsProbabilityMeasure R' := hR'.isProbabilityMeasure
  have hjQ : ∀ n, ∀ᵐ f ∂Q n, NoNegJump f := fun n =>
    (freeAndBridges_isBridgeLawTo_zero (hQ n)).ae_noNegJump (hT n) (hX n) (hint n)
  have hjQ' : ∀ᵐ f ∂Q', NoNegJump f :=
    (freeAndBridges_isBridgeLawTo_zero hQ').ae_noNegJump hT' hX' hint'
  have hjR : ∀ n, ∀ᵐ f ∂R n, NoNegJump f := fun n =>
    (hR n).ae_noNegJump (hT n) (hX n) (hint n)
  have hjR' : ∀ᵐ f ∂R', NoNegJump f := hR'.ae_noNegJump hT' hX' hint'
  have hRconv : TendstoInDistribution (fun _ f => f) atTop (fun f => f) R R' :=
    tendstoInDistribution_bridgeTo hT hX hint hT' hX' hint' hconv x hR hR'
  let w : I → ℕ → ℝ → ℝ := fun a n y =>
    transitionDensity (X n) (P n) (1 - freeAndBridges_oneSub a) (x - y) *
        transitionDensity (X n) (P n) 1 0 /
      (transitionDensity (X n) (P n) (1 - freeAndBridges_oneSub a) (-y) *
        transitionDensity (X n) (P n) 1 x)
  let w' : I → ℝ → ℝ := fun a y =>
    transitionDensity X' P' (1 - freeAndBridges_oneSub a) (x - y) *
        transitionDensity X' P' 1 0 /
      (transitionDensity X' P' (1 - freeAndBridges_oneSub a) (-y) *
        transitionDensity X' P' 1 x)
  have hw : ∀ a, 0 < a → a < 1 → ∀ n, Continuous (w a n) := by
    intro a ha0 ha1 n
    have h1a_pos : (0 : ℝ≥0) < 1 - freeAndBridges_oneSub a :=
      freeAndBridges_one_sub_oneSub_pos ha1
    have h1_pos : (0 : ℝ≥0) < 1 := by norm_num
    have hnum : Continuous (fun y : ℝ =>
        transitionDensity (X n) (P n) (1 - freeAndBridges_oneSub a) (x - y) *
          transitionDensity (X n) (P n) 1 0) :=
      ((continuous_transitionDensity (hint n) h1a_pos).comp
        (continuous_const.sub continuous_id)).mul continuous_const
    have hden : Continuous (fun y : ℝ =>
        transitionDensity (X n) (P n) (1 - freeAndBridges_oneSub a) (-y) *
          transitionDensity (X n) (P n) 1 x) :=
      ((continuous_transitionDensity (hint n) h1a_pos).comp continuous_neg).mul continuous_const
    exact hnum.div hden (fun y => (mul_pos
      (transitionDensity_pos (hT n) (hX n) (hint n) h1a_pos (-y))
      (transitionDensity_pos (hT n) (hX n) (hint n) h1_pos x)).ne')
  have hw0 : ∀ a, 0 < a → a < 1 → ∀ n y, 0 ≤ w a n y := by
    intro a ha0 ha1 n y
    have h1a_pos : (0 : ℝ≥0) < 1 - freeAndBridges_oneSub a :=
      freeAndBridges_one_sub_oneSub_pos ha1
    have h1_pos : (0 : ℝ≥0) < 1 := by norm_num
    simpa only [w] using div_nonneg
      (mul_nonneg (transitionDensity_nonneg (hX n) (hint n) h1a_pos (x - y))
        (transitionDensity_nonneg (hX n) (hint n) h1_pos 0))
      (mul_pos (transitionDensity_pos (hT n) (hX n) (hint n) h1a_pos (-y))
        (transitionDensity_pos (hT n) (hX n) (hint n) h1_pos x)).le
  have hloc : ∀ a, 0 < a → a < 1 → TendstoLocallyUniformly (w a) (w' a) atTop := by
    intro a ha0 ha1
    simpa only [w, w'] using
      freeAndBridges_bridgeTo_weights_locallyUniform hT' hX' hint' hconv x a ha1
  have hlaw : ∀ a : I, 0 < a → a < 1 → ∀ n, (R n).map (stop (a : ℝ)) =
      ((Q n).withDensity fun f => ENNReal.ofReal (w a n (f a))).map (stop (a : ℝ)) := by
    intro a ha0 ha1 n
    simpa only [w] using
      freeAndBridges_bridgeTo_prefix_weight (hT n) (hX n) (hint n) (hQ n) (hR n) a ha0 ha1
  have hlaw' : ∀ a : I, 0 < a → a < 1 → R'.map (stop (a : ℝ)) =
      (Q'.withDensity fun f => ENNReal.ofReal (w' a (f a))).map (stop (a : ℝ)) := by
    intro a ha0 ha1
    simpa only [w'] using
      freeAndBridges_bridgeTo_prefix_weight hT' hX' hint' hQ' hR' a ha0 ha1
  have hcodes' : CodesConverge {t : I | t < 1} R R' :=
    CodesConverge.of_weight (Q := Q) (R := R) (Q' := Q') (R' := R')
      hcodes hjQ hjQ' hjR hjR' hRconv hw hw0 hloc hlaw hlaw'
  obtain ⟨K, hKpos, hK⟩ :=
    exists_forall_measure_not_oscCover_bridgeTo_le hT hX hint hT' hX' hint' hconv x hR
  exact labelledLooptreesConverge_of_codes hjR hjR' hK freeAndBridges_dense_Iio_one hcodes'

end LevyMaps
