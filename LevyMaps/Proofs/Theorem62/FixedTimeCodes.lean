module

public import LevyMaps.Proofs.Theorem62.CodesConverge
public import LevyMaps.Proofs.Theorem62.CodesOfWords
public import LevyMaps.Proofs.Theorem62.Reduction
public import LevyMaps.Proofs.Levy.RandomTimes
public import BGW.Probability.WeakConvergence

/-!
# The labelled looptrees of limits of random words converge
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval

private lemma pathInf_self_I (f : D 1 ℝ) (t : I) : pathInf f t t = f t := by
  unfold pathInf
  have himg : f '' Icc t t = {f t} := by
    rw [Icc_self]
    ext y
    simp
  rw [himg, csInf_singleton]

private lemma leftLim_zero_I (f : D 1 ℝ) : Function.leftLim f 0 = f 0 :=
  leftLim_eq_of_isBot (fun b : I => b.2.1)

private lemma residual_nonneg_I {f : D 1 ℝ} (hf : NoNegJump f) (r t : I) :
    0 ≤ residual f r t := by
  unfold residual
  split_ifs with h
  · rcases h with hprec | heq
    · exact sub_nonneg.mpr hprec.2
    · subst r
      rw [pathInf_self_I]
      exact sub_nonneg.mpr (hf t)
  · exact le_rfl

private lemma continuousPart_zero_I (f : D 1 ℝ) : continuousPart f 0 = 0 := by
  unfold continuousPart
  have hIic : Iic (0 : I) = {(0 : I)} := by
    ext x
    constructor
    · intro hx
      exact le_antisymm hx bot_le
    · intro hx
      rw [mem_singleton_iff] at hx
      subst hx
      exact le_rfl
  have himg : (fun s : I => pathInf f s 0) '' Iic (0 : I) = {f 0} := by
    rw [hIic, Set.image_singleton, pathInf_self_I]
  rw [himg, measureReal_def, measure_singleton]
  simp

private lemma residual_zero_right_I {f : D 1 ℝ} (hf : NoNegJump f) (r : I) :
    residual f r 0 = 0 := by
  have hsum := NoNegJump.continuousPart_add_tsum_residual hf 0
  have hrhs : f 0 - pathInf f 0 0 = 0 := by rw [pathInf_self_I, sub_self]
  have hCnonneg : 0 ≤ continuousPart f 0 := measureReal_nonneg
  have hRsum_nonneg : 0 ≤ ∑' s : I, residual f s 0 :=
    tsum_nonneg fun s => residual_nonneg_I hf s 0
  have hzero : continuousPart f 0 + ∑' s : I, residual f s 0 = 0 := by
    rw [hsum, hrhs]
  have hRsum0 : ∑' s : I, residual f s 0 = 0 := by linarith
  have hle : residual f r 0 ≤ ∑' s : I, residual f s 0 :=
    (NoNegJump.summable_residual hf 0).le_tsum r
      (fun s _ => residual_nonneg_I hf s 0)
  have hnonneg := residual_nonneg_I hf r 0
  linarith

private lemma labelCovariance_zero_left_I {f : D 1 ℝ} (hf : NoNegJump f) (a : ℝ) (t : I) :
    labelCovariance a f 0 t = 0 := by
  have hC0 := continuousPart_zero_I f
  have hres0 := residual_zero_right_I hf
  have hbdd : BddBelow (continuousPart f '' uIcc (0 : I) t) := ⟨0, by
    rintro y ⟨q, _, rfl⟩
    exact measureReal_nonneg⟩
  have hsInf : sInf (continuousPart f '' uIcc (0 : I) t) = 0 := by
    apply le_antisymm
    · exact csInf_le hbdd ⟨0, Set.left_mem_uIcc, hC0⟩
    · refine le_csInf ⟨continuousPart f 0, 0, Set.left_mem_uIcc, rfl⟩ ?_
      rintro y ⟨q, _, rfl⟩
      exact measureReal_nonneg
  have hterm : ∀ r : I, min (residual f r 0) (residual f r t) -
      residual f r 0 * residual f r t / (f r - Function.leftLim f r) = 0 := by
    intro r
    have hmin : min (residual f r 0) (residual f r t) = 0 := by
      rw [hres0 r, min_eq_left (residual_nonneg_I hf r t)]
    rw [hmin, hres0 r]
    simp
  have htsum : (∑' r : I, (min (residual f r 0) (residual f r t) -
      residual f r 0 * residual f r t / (f r - Function.leftLim f r))) = 0 := by
    rw [tsum_congr hterm, tsum_zero]
  unfold labelCovariance
  rw [hsInf, htsum]
  ring

private lemma pathLoopDist_min_max_eq {f : D 1 ℝ} (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a)
    (s t : I) :
    pathLoopDist a f (min s t) (max s t) = pathLoopDist a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hf ha
  rw [← hd]
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst]
  · rw [min_eq_right hts, max_eq_left hts]
    exact d.comm t s

private lemma pathLabelVar_min_max_eq {f : D 1 ℝ} (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a)
    (s t : I) :
    pathLabelVar a f (min s t) (max s t) = pathLabelVar a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLabelVar hf ha
  rw [← hd]
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst]
  · rw [min_eq_right hts, max_eq_left hts]
    exact d.comm t s

private lemma pathCode_zero_eq_pathLoopDist {f : D 1 ℝ} (hf : NoNegJump f) (s t : I) :
    pathCode f 0 (s, t) = pathLoopDist (1 / 2) f s t := by
  simp only [pathCode, ↓reduceIte]
  exact pathLoopDist_min_max_eq hf (by norm_num : (0 : ℝ) ≤ 1 / 2) s t

private lemma pathCode_one_eq_pathLabelVar {f : D 1 ℝ} (hf : NoNegJump f) (s t : I) :
    pathCode f 1 (s, t) = pathLabelVar (1 / 3) f s t := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [pathCode, h10, ↓reduceIte]
  exact pathLabelVar_min_max_eq hf (by norm_num : (0 : ℝ) ≤ 1 / 3) s t

/-- The covariance of the labels is recovered from the variance codes. -/
theorem NoNegJump.labelCovariance_eq_pathCode {f : D 1 ℝ} (hf : NoNegJump f) (s t : I) :
    labelCovariance (1 / 3) f s t =
      (pathCode f 1 (0, s) + pathCode f 1 (0, t) - pathCode f 1 (s, t)) / 2 := by
  have hss : pathCode f 1 (0, s) = labelCovariance (1 / 3) f s s := by
    have hcode := pathCode_one_eq_pathLabelVar hf 0 s
    have hinc := NoNegJump.labelCovariance_increment hf (1 / 3) 0 s
    have h00 := labelCovariance_zero_left_I hf (1 / 3) 0
    have h0s := labelCovariance_zero_left_I hf (1 / 3) s
    linarith
  have htt : pathCode f 1 (0, t) = labelCovariance (1 / 3) f t t := by
    have hcode := pathCode_one_eq_pathLabelVar hf 0 t
    have hinc := NoNegJump.labelCovariance_increment hf (1 / 3) 0 t
    have h00 := labelCovariance_zero_left_I hf (1 / 3) 0
    have h0t := labelCovariance_zero_left_I hf (1 / 3) t
    linarith
  have hst : pathCode f 1 (s, t) = pathLabelVar (1 / 3) f s t :=
    pathCode_one_eq_pathLabelVar hf s t
  rw [hss, htt, hst]
  have hinc := NoNegJump.labelCovariance_increment hf (1 / 3) s t
  linarith

private instance fixedTimeCodesVolumeI_isOpenPosMeasure :
    Measure.IsOpenPosMeasure (volume : Measure I) where
  open_pos U hU hne := by
    rw [unitInterval.volume_apply]
    obtain ⟨x, hxU⟩ := hne
    rw [Metric.isOpen_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU x hxU
    let a : ℝ := max 0 ((x : ℝ) - ε / 2)
    let b : ℝ := min 1 ((x : ℝ) + ε / 2)
    have hx0 : (0 : ℝ) ≤ x := x.2.1
    have hx1 : (x : ℝ) ≤ 1 := x.2.2
    have hab : a < b := by
      dsimp [a, b]
      refine lt_min ?_ ?_
      · exact max_lt (by norm_num) (by linarith)
      · exact max_lt (by linarith) (by linarith)
    have hIoo : Ioo a b ⊆ Subtype.val '' U := by
      rintro y ⟨hay, hyb⟩
      have hy0 : (0 : ℝ) ≤ y := le_trans (le_max_left _ _) hay.le
      have hy1 : y ≤ 1 := le_trans hyb.le (min_le_left _ _)
      refine ⟨⟨y, hy0, hy1⟩, ?_, rfl⟩
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have hyl : (x : ℝ) - ε / 2 < y := lt_of_le_of_lt (le_max_right _ _) hay
      have hyr : y < (x : ℝ) + ε / 2 := lt_of_lt_of_le hyb (min_le_right _ _)
      constructor <;> linarith
    have hpos : 0 < volume (Ioo a b) := by
      rw [Real.volume_Ioo, ENNReal.ofReal_pos]
      linarith
    exact (hpos.trans_le (measure_mono hIoo)).ne'

private lemma loopCode_eq_pathLoopDist {a : ℝ} (ha : 0 ≤ a) {f : D 1 ℝ}
    (hf : NoNegJump f) (s t : I) :
    loopCode a f (s, t) = pathLoopDist a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (a := a) hf ha
  have hdist : (pathLoopPseudometric a f).distance = pathLoopDist a f := by
    unfold pathLoopPseudometric
    split_ifs with h
    · exact h.choose_spec
    · exact absurd ⟨d, hd⟩ h
  change (pathLoopPseudometric a f).distance s t = pathLoopDist a f s t
  rw [hdist]

private lemma pathCode_zero_eq_loopCode {f : D 1 ℝ} (hf : NoNegJump f) (z : I × I) :
    pathCode f 0 z = loopCode (1 / 2) f z := by
  rcases z with ⟨s, t⟩
  rw [pathCode_zero_eq_pathLoopDist hf s t,
    loopCode_eq_pathLoopDist (by norm_num : (0 : ℝ) ≤ 1 / 2) hf s t]

private lemma exists_measurable_pathCode (b : Fin 2) (z : I × I) :
    ∃ G : D 1 ℝ → ℝ, Measurable G ∧ ∀ f, NoNegJump f → pathCode f b z = G f := by
  by_cases hb : b = 0
  · subst hb
    obtain ⟨G, hGm, hG⟩ :=
      exists_measurable_pathLoopDist (1 / 2) (min z.1 z.2) (max z.1 z.2)
    refine ⟨G, hGm, fun f hf => ?_⟩
    have hcode : pathCode f 0 z = pathLoopDist (1 / 2) f (min z.1 z.2) (max z.1 z.2) := by
      simp only [pathCode, ↓reduceIte]
    rw [hcode]
    exact hG f hf
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst hb1
    obtain ⟨Gss, hGssm, hGsseq⟩ :=
      exists_measurable_labelCovariance (1 / 3) (min z.1 z.2) (min z.1 z.2)
    obtain ⟨Gtt, hGttm, hGtteq⟩ :=
      exists_measurable_labelCovariance (1 / 3) (max z.1 z.2) (max z.1 z.2)
    obtain ⟨Gst, hGstm, hGsteq⟩ :=
      exists_measurable_labelCovariance (1 / 3) (min z.1 z.2) (max z.1 z.2)
    refine ⟨fun f => Gss f + Gtt f - 2 * Gst f,
      (hGssm.add hGttm).sub
        ((continuous_const.measurable : Measurable (fun _ : D 1 ℝ => (2 : ℝ))).mul hGstm), ?_⟩
    intro f hf
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hcode : pathCode f 1 z = pathLabelVar (1 / 3) f (min z.1 z.2) (max z.1 z.2) := by
      simp only [pathCode, h10, ↓reduceIte]
    rw [hcode]
    have hinc := NoNegJump.labelCovariance_increment hf (1 / 3) (min z.1 z.2) (max z.1 z.2)
    rw [← hinc, hGsseq f hf, hGtteq f hf, hGsteq f hf]

private lemma aemeasurable_pathCode_comp {Φ : D 1 ℝ → D 1 ℝ} (hΦm : Measurable Φ)
    {Q : Measure (D 1 ℝ)} (hjump : ∀ᵐ f ∂Q, NoNegJump (Φ f)) (b : Fin 2) (z : I × I) :
    AEMeasurable (fun ω => pathCode (Φ ω) b z) Q := by
  obtain ⟨G, hGm, hG⟩ := exists_measurable_pathCode b z
  have hcomp : AEMeasurable (fun ω => G (Φ ω)) Q := (hGm.comp hΦm).aemeasurable
  refine (aemeasurable_congr ?_).mp hcomp
  filter_upwards [hjump] with ω hω
  exact (hG (Φ ω) hω).symm

private lemma continuous_pathCode_of_noNegJump {f : D 1 ℝ} (hf : NoNegJump f) (b : Fin 2) :
    Continuous (fun z : I × I => pathCode f b z) := by
  by_cases hb : b = 0
  · subst hb
    have hcont : Continuous (fun z : I × I => pathLoopDist (1 / 2) f z.1 z.2) := by
      obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist hf (by norm_num : (0 : ℝ) ≤ 1 / 2)
      have h := d.continuous_distance
      have hfun : (fun z : I × I => d.distance z.1 z.2) =
          fun z : I × I => pathLoopDist (1 / 2) f z.1 z.2 := by
        funext z
        rw [hd]
      rwa [hfun] at h
    refine hcont.congr ?_
    intro z
    exact (pathCode_zero_eq_pathLoopDist hf z.1 z.2).symm
  · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
    subst hb1
    have hcont : Continuous (fun z : I × I => pathLabelVar (1 / 3) f z.1 z.2) := by
      obtain ⟨d, hd⟩ := NoNegJump.exists_pathLabelVar hf (by norm_num : (0 : ℝ) ≤ 1 / 3)
      have h := d.continuous_distance
      have hfun : (fun z : I × I => d.distance z.1 z.2) =
          fun z : I × I => pathLabelVar (1 / 3) f z.1 z.2 := by
        funext z
        rw [hd]
      rwa [hfun] at h
    refine hcont.congr ?_
    intro z
    exact (pathCode_one_eq_pathLabelVar hf z.1 z.2).symm

private lemma pathLabelVar_abs_sub_le {f : D 1 ℝ} (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a)
    (s t u v : I) :
    |pathLabelVar a f s t - pathLabelVar a f u v| ≤
      pathLabelVar a f s u + pathLabelVar a f t v := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLabelVar hf ha
  rw [← hd]
  have h1 := d.triangle s u t
  have h2 := d.triangle u v t
  have h3 := d.triangle u s v
  have h4 := d.triangle s t v
  have hsu : d.distance s u = d.distance u s := d.comm s u
  have htv : d.distance t v = d.distance v t := d.comm t v
  rw [abs_le]
  constructor <;> linarith

private lemma eventually_measure_pathCode_zero_le
    {Φ : D 1 ℝ → D 1 ℝ} {Q : ℕ → Measure (D 1 ℝ)} {Q' : Measure (D 1 ℝ)}
    [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure Q']
    (hΦm : Measurable Φ)
    (hjump : ∀ n, ∀ᵐ f ∂Q n, NoNegJump (Φ f))
    (hImageConv : TendstoInDistribution (fun _ f => f) atTop (fun f => f)
      (fun n => (Q n).map Φ) (Q'.map Φ))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      Q n {ω | ∃ x y : I × I, dist x y ≤ δ ∧
        ε < |pathCode (Φ ω) 0 x - pathCode (Φ ω) 0 y|} ≤ ENNReal.ofReal η := by
  have hjump_img : ∀ n, ∀ᵐ f ∂((Q n).map Φ), NoNegJump f := fun n =>
    (ae_map_iff hΦm.aemeasurable measurableSet_noNegJump).mpr (hjump n)
  obtain ⟨δ, hδpos, hev⟩ := exists_eventually_measure_loopCode_le
    (Q := fun n => (Q n).map Φ) (Q' := Q'.map Φ) hjump_img hImageConv
    (a := 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (ε := ε) hε hη
  refine ⟨δ, hδpos, ?_⟩
  filter_upwards [hev] with n hn
  let Bad : Set (D 1 ℝ) := {f | ¬ NoNegJump f} ∪
    {f | ∃ x y : I × I, dist x y ≤ δ ∧
      ε < |loopCode (1 / 2) f x - loopCode (1 / 2) f y|}
  have hsub : {ω | ∃ x y : I × I, dist x y ≤ δ ∧
      ε < |pathCode (Φ ω) 0 x - pathCode (Φ ω) 0 y|} ⊆ Φ ⁻¹' Bad := by
    rintro ω ⟨x, y, hxy, hεabs⟩
    by_cases hno : NoNegJump (Φ ω)
    · refine Set.mem_preimage.mpr (Or.inr ⟨x, y, hxy, ?_⟩)
      have hx := pathCode_zero_eq_loopCode hno x
      have hy := pathCode_zero_eq_loopCode hno y
      simpa [hx, hy] using hεabs
    · exact Set.mem_preimage.mpr (Or.inl hno)
  have hzero : ((Q n).map Φ) {f | ¬ NoNegJump f} = 0 := ae_iff.mp (hjump_img n)
  calc Q n {ω | ∃ x y : I × I, dist x y ≤ δ ∧
        ε < |pathCode (Φ ω) 0 x - pathCode (Φ ω) 0 y|}
      ≤ Q n (Φ ⁻¹' Bad) := measure_mono hsub
    _ ≤ ((Q n).map Φ) Bad := Measure.le_map_apply hΦm.aemeasurable Bad
    _ ≤ ((Q n).map Φ) {f | ¬ NoNegJump f} +
        ((Q n).map Φ) {f | ∃ x y : I × I, dist x y ≤ δ ∧
          ε < |loopCode (1 / 2) f x - loopCode (1 / 2) f y|} := measure_union_le _ _
    _ = ((Q n).map Φ) {f | ∃ x y : I × I, dist x y ≤ δ ∧
          ε < |loopCode (1 / 2) f x - loopCode (1 / 2) f y|} := by rw [hzero, zero_add]
    _ ≤ ENNReal.ofReal η := hn

private lemma eventually_measure_pathCode_one_le
    {Φ : D 1 ℝ → D 1 ℝ} {Q : ℕ → Measure (D 1 ℝ)} {Q' : Measure (D 1 ℝ)}
    [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure Q']
    (hΦm : Measurable Φ)
    (hjump : ∀ n, ∀ᵐ f ∂Q n, NoNegJump (Φ f))
    (hImageConv : TendstoInDistribution (fun _ f => f) atTop (fun f => f)
      (fun n => (Q n).map Φ) (Q'.map Φ))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ n in atTop,
      Q n {ω | ∃ x y : I × I, dist x y ≤ δ ∧
        ε < |pathCode (Φ ω) 1 x - pathCode (Φ ω) 1 y|} ≤ ENNReal.ofReal η := by
  have hjump_img : ∀ n, ∀ᵐ f ∂((Q n).map Φ), NoNegJump f := fun n =>
    (ae_map_iff hΦm.aemeasurable measurableSet_noNegJump).mpr (hjump n)
  obtain ⟨δ, hδpos, hev⟩ := exists_eventually_measure_loopCode_le
    (Q := fun n => (Q n).map Φ) (Q' := Q'.map Φ) hjump_img hImageConv
    (a := 1 / 3) (by norm_num : (0 : ℝ) ≤ 1 / 3) (ε := ε / 3) (by positivity) hη
  refine ⟨δ, hδpos, ?_⟩
  filter_upwards [hev] with n hn
  let Bad : Set (D 1 ℝ) := {f | ¬ NoNegJump f} ∪
    {f | ∃ p q : I × I, dist p q ≤ δ ∧
      ε / 3 < |loopCode (1 / 3) f p - loopCode (1 / 3) f q|}
  have hgood : ∀ f, NoNegJump f → f ∉ Bad →
      ∀ x y : I × I, dist x y ≤ δ →
        |pathCode f 1 x - pathCode f 1 y| ≤ ε := by
    intro f hf hnot x y hxy
    have hosc : ∀ p q : I × I, dist p q ≤ δ →
        |loopCode (1 / 3) f p - loopCode (1 / 3) f q| ≤ ε / 3 := by
      intro p q hpq
      exact le_of_not_gt fun hgt => hnot (Or.inr ⟨p, q, hpq, hgt⟩)
    have hx1 : dist x.1 y.1 ≤ δ := (max_le_iff.mp (by rwa [Prod.dist_eq] at hxy)).1
    have hx2 : dist x.2 y.2 ≤ δ := (max_le_iff.mp (by rwa [Prod.dist_eq] at hxy)).2
    have hloop1 : pathLoopDist (1 / 3) f x.1 y.1 ≤ ε / 3 := by
      have hd : dist (x.1, y.1) (x.1, x.1) ≤ δ := by
        rw [Prod.dist_eq]
        dsimp
        rw [dist_self, max_eq_right dist_nonneg, dist_comm]
        exact hx1
      have h := hosc (x.1, y.1) (x.1, x.1) hd
      have hself : loopCode (1 / 3) f (x.1, x.1) = 0 :=
        (pathLoopPseudometric (1 / 3) f).self x.1
      have hloop : loopCode (1 / 3) f (x.1, y.1) = pathLoopDist (1 / 3) f x.1 y.1 :=
        loopCode_eq_pathLoopDist (by norm_num : (0 : ℝ) ≤ 1 / 3) hf x.1 y.1
      rw [hself, hloop, sub_zero] at h
      exact (abs_le.mp h).2
    have hloop2 : pathLoopDist (1 / 3) f x.2 y.2 ≤ ε / 3 := by
      have hd : dist (x.2, y.2) (x.2, x.2) ≤ δ := by
        rw [Prod.dist_eq]
        dsimp
        rw [dist_self, max_eq_right dist_nonneg, dist_comm]
        exact hx2
      have h := hosc (x.2, y.2) (x.2, x.2) hd
      have hself : loopCode (1 / 3) f (x.2, x.2) = 0 :=
        (pathLoopPseudometric (1 / 3) f).self x.2
      have hloop : loopCode (1 / 3) f (x.2, y.2) = pathLoopDist (1 / 3) f x.2 y.2 :=
        loopCode_eq_pathLoopDist (by norm_num : (0 : ℝ) ≤ 1 / 3) hf x.2 y.2
      rw [hself, hloop, sub_zero] at h
      exact (abs_le.mp h).2
    have hV1 : pathLabelVar (1 / 3) f x.1 y.1 ≤ ε / 3 :=
      (NoNegJump.pathLabelVar_le_pathLoopDist hf (1 / 3) x.1 y.1).trans hloop1
    have hV2 : pathLabelVar (1 / 3) f x.2 y.2 ≤ ε / 3 :=
      (NoNegJump.pathLabelVar_le_pathLoopDist hf (1 / 3) x.2 y.2).trans hloop2
    have hx := pathCode_one_eq_pathLabelVar hf x.1 x.2
    have hy := pathCode_one_eq_pathLabelVar hf y.1 y.2
    rw [hx, hy]
    calc |pathLabelVar (1 / 3) f x.1 x.2 - pathLabelVar (1 / 3) f y.1 y.2|
        ≤ pathLabelVar (1 / 3) f x.1 y.1 + pathLabelVar (1 / 3) f x.2 y.2 :=
          pathLabelVar_abs_sub_le hf (by norm_num : (0 : ℝ) ≤ 1 / 3) x.1 x.2 y.1 y.2
      _ ≤ ε / 3 + ε / 3 := add_le_add hV1 hV2
      _ ≤ ε := by linarith
  have hsub : {ω | ∃ x y : I × I, dist x y ≤ δ ∧
      ε < |pathCode (Φ ω) 1 x - pathCode (Φ ω) 1 y|} ⊆ Φ ⁻¹' Bad := by
    rintro ω ⟨x, y, hxy, hεabs⟩
    by_cases hno : NoNegJump (Φ ω)
    · refine Set.mem_preimage.mpr (Or.inr ?_)
      by_contra hnot
      have hnotBad : (Φ ω) ∉ Bad := by
        intro hmem
        rcases hmem with hneg | hpos
        · exact hneg hno
        · exact hnot hpos
      exact not_lt_of_ge (hgood (Φ ω) hno hnotBad x y hxy) hεabs
    · exact Set.mem_preimage.mpr (Or.inl hno)
  have hzero : ((Q n).map Φ) {f | ¬ NoNegJump f} = 0 := ae_iff.mp (hjump_img n)
  calc Q n {ω | ∃ x y : I × I, dist x y ≤ δ ∧
        ε < |pathCode (Φ ω) 1 x - pathCode (Φ ω) 1 y|}
      ≤ Q n (Φ ⁻¹' Bad) := measure_mono hsub
    _ ≤ ((Q n).map Φ) Bad := Measure.le_map_apply hΦm.aemeasurable Bad
    _ ≤ ((Q n).map Φ) {f | ¬ NoNegJump f} +
        ((Q n).map Φ) {f | ∃ p q : I × I, dist p q ≤ δ ∧
          ε / 3 < |loopCode (1 / 3) f p - loopCode (1 / 3) f q|} := measure_union_le _ _
    _ = ((Q n).map Φ) {f | ∃ p q : I × I, dist p q ≤ δ ∧
          ε / 3 < |loopCode (1 / 3) f p - loopCode (1 / 3) f q|} := by rw [hzero, zero_add]
    _ ≤ ENNReal.ofReal η := hn

/-- In the setting of `tendstoInDistribution_pathCode_uniform`, the paths `Φ f` converge in law jointly with
their codes at all fixed times. -/
theorem codesConverge_map_of_isWordLimit {Φ : D 1 ℝ → D 1 ℝ} {Q : ℕ → Measure (D 1 ℝ)}
    {Q' : Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure Q']
    (hQ : ∀ n, IsWordLimit Φ (Q n))
    (hconv : TendstoInDistribution (fun _ f => f) atTop (fun f => f) Q Q')
    (hΦm : Measurable Φ) (hΦ : ∀ n, ∀ᵐ f ∂Q n, ContinuousAt Φ f) (hΦ' : ∀ᵐ f ∂Q', ContinuousAt Φ f)
    (hjump : ∀ n, ∀ᵐ f ∂Q n, NoNegJump (Φ f)) (hjump' : ∀ᵐ f ∂Q', NoNegJump (Φ f)) :
    CodesConverge univ (fun n => (Q n).map Φ) (Q'.map Φ) := by
  classical
  have hjump_img : ∀ n, ∀ᵐ f ∂((Q n).map Φ), NoNegJump f := fun n =>
    (ae_map_iff hΦm.aemeasurable measurableSet_noNegJump).mpr (hjump n)
  have hjump'_img : ∀ᵐ f ∂(Q'.map Φ), NoNegJump f :=
    (ae_map_iff hΦm.aemeasurable measurableSet_noNegJump).mpr hjump'
  have hImageConv : TendstoInDistribution (fun _ f => f) atTop (fun f => f)
      (fun n => (Q n).map Φ) (Q'.map Φ) := by
    let P : ℕ → ProbabilityMeasure (D 1 ℝ) := fun n => ⟨Q n, inferInstance⟩
    let Qp : ProbabilityMeasure (D 1 ℝ) := ⟨Q', inferInstance⟩
    have hPQ : Tendsto P atTop (𝓝 Qp) := by
      simpa only [P, Qp, Measure.map_id'] using hconv.tendsto
    have hmap := BGW.Probability.tendsto_map_of_ae_continuousAt
      (P := P) (Q := Qp) (L := atTop) hPQ (h := Φ)
      (fun _ => hΦm.aemeasurable) hΦ'
    have hfun : ∀ n, (P n).map Φ =
        (⟨(Q n).map Φ, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ)) :=
      fun _ => Subtype.ext rfl
    have hlim : Qp.map Φ = (⟨Q'.map Φ, inferInstance⟩ : ProbabilityMeasure (D 1 ℝ)) :=
      Subtype.ext rfl
    refine ⟨fun _ => aemeasurable_id, aemeasurable_id, ?_⟩
    have h := hmap.congr hfun
    rw [hlim] at h
    simpa only [Measure.map_id'] using h
  intro q z _
  let α := Fin q × Fin q ⊕ Fin q
  let q0 := Fintype.card α
  let e : α ≃ Fin q0 := Fintype.equivFin α
  let idx2 : Fin q → Fin q → Fin q0 := fun i j => e (Sum.inl (i, j))
  let idx0 : Fin q → Fin q0 := fun i => e (Sum.inr i)
  let fixedPair : Fin q0 → I × I := fun k =>
    match e.symm k with
    | Sum.inl ij => (z ij.1, z ij.2)
    | Sum.inr i => ((0 : I), z i)
  have hpair : ∀ i j, fixedPair (idx2 i j) = (z i, z j) := by
    intro i j
    simp [fixedPair, idx2]
  have hzero : ∀ i, fixedPair (idx0 i) = ((0 : I), z i) := by
    intro i
    simp [fixedPair, idx0]
  have hFixed : TendstoInDistribution
      (fun _ (ω : D 1 ℝ) =>
        (Φ ω, fun (b : Fin 2) (k : Fin q0) => pathCode (Φ ω) b (fixedPair k)))
      atTop
      (fun ω : D 1 ℝ =>
        (Φ ω, fun (b : Fin 2) (k : Fin q0) => pathCode (Φ ω) b (fixedPair k)))
      Q Q' := by
    refine tendstoInDistribution_fixedPoints
      (K := I × I) (ρ := (volume : Measure (I × I))) (E := D 1 ℝ) (B := Fin 2)
      (Ω := fun _ => D 1 ℝ) (μ := Q) (Ω' := D 1 ℝ) (μ' := Q')
      (X := fun _ ω => Φ ω)
      (c := fun _ ω (b : Fin 2) (p : I × I) => pathCode (Φ ω) b p)
      (X' := fun ω => Φ ω)
      (c' := fun ω (b : Fin 2) (p : I × I) => pathCode (Φ ω) b p)
      (fun _ => hΦm.aemeasurable) hΦm.aemeasurable
      (fun n b p => aemeasurable_pathCode_comp hΦm (hjump n) b p)
      (fun b p => aemeasurable_pathCode_comp hΦm hjump' b p)
      (by
        filter_upwards [hjump'] with ω hω
        intro b
        exact continuous_pathCode_of_noNegJump hω b)
      q0
      (tendstoInDistribution_pathCode_uniform hQ hconv hΦ hΦ' hjump hjump' q0)
      (by
        intro b ε hε η hη
        by_cases hb : b = 0
        · subst hb
          exact eventually_measure_pathCode_zero_le hΦm hjump hImageConv hε hη
        · have hb1 : b = 1 := Fin.eq_one_of_ne_zero b hb
          subst hb1
          exact eventually_measure_pathCode_one_le hΦm hjump hImageConv hε hη)
      fixedPair
  let recMap : (D 1 ℝ × (Fin 2 → Fin q0 → ℝ)) →
      (D 1 ℝ × ((Fin q → Fin q → ℝ) × (Fin q → Fin q → ℝ))) :=
    fun p =>
      (p.1, (fun i j : Fin q => p.2 (0 : Fin 2) (idx2 i j),
        fun i j : Fin q =>
          (p.2 (1 : Fin 2) (idx0 i) + p.2 (1 : Fin 2) (idx0 j) -
            p.2 (1 : Fin 2) (idx2 i j)) / 2))
  have hrec_cont : Continuous recMap := by
    have hcoord : ∀ (b : Fin 2) (k : Fin q0),
        Continuous (fun p : D 1 ℝ × (Fin 2 → Fin q0 → ℝ) => p.2 b k) := fun b k =>
      (continuous_apply k).comp ((continuous_apply b).comp continuous_snd)
    refine Continuous.prodMk continuous_fst ?_
    refine Continuous.prodMk ?_ ?_
    · exact continuous_pi fun i => continuous_pi fun j => hcoord 0 (idx2 i j)
    · exact continuous_pi fun i => continuous_pi fun j =>
        (((hcoord 1 (idx0 i)).add (hcoord 1 (idx0 j))).sub
          (hcoord 1 (idx2 i j))).div_const 2
  let G : D 1 ℝ → (D 1 ℝ × ((Fin q → Fin q → ℝ) × (Fin q → Fin q → ℝ))) :=
    fun f => recMap (f, fun (b : Fin 2) (k : Fin q0) => pathCode f b (fixedPair k))
  have hG : TendstoInDistribution (fun _ ω => G (Φ ω)) atTop (fun ω => G (Φ ω)) Q Q' := by
    have hcomp := hFixed.continuous_comp hrec_cont
    simpa [G, Function.comp_def] using hcomp
  let codeMeas : (b : Fin 2) → (k : Fin q0) → D 1 ℝ → ℝ :=
    fun b k => (exists_measurable_pathCode b (fixedPair k)).choose
  have hcodeMeas : ∀ b k, Measurable (codeMeas b k) := fun b k =>
    (exists_measurable_pathCode b (fixedPair k)).choose_spec.1
  have hcodeMeas_eq : ∀ b k f, NoNegJump f →
      pathCode f b (fixedPair k) = codeMeas b k f := fun b k f hf =>
    (exists_measurable_pathCode b (fixedPair k)).choose_spec.2 f hf
  let Gmeas : D 1 ℝ → (D 1 ℝ × ((Fin q → Fin q → ℝ) × (Fin q → Fin q → ℝ))) :=
    fun f => recMap (f, fun (b : Fin 2) (k : Fin q0) => codeMeas b k f)
  have hGmeas : TendstoInDistribution (fun _ ω => Gmeas (Φ ω)) atTop
      (fun ω => Gmeas (Φ ω)) Q Q' := by
    refine hG.congr ?_ ?_
    · intro n
      filter_upwards [hjump n] with ω hω
      simp only [G, Gmeas]
      have hfun : (fun (b : Fin 2) (k : Fin q0) => pathCode (Φ ω) b (fixedPair k)) =
          fun (b : Fin 2) (k : Fin q0) => codeMeas b k (Φ ω) := by
        funext b k
        exact hcodeMeas_eq b k (Φ ω) hω
      rw [hfun]
    · filter_upwards [hjump'] with ω hω
      simp only [G, Gmeas]
      have hfun : (fun (b : Fin 2) (k : Fin q0) => pathCode (Φ ω) b (fixedPair k)) =
          fun (b : Fin 2) (k : Fin q0) => codeMeas b k (Φ ω) := by
        funext b k
        exact hcodeMeas_eq b k (Φ ω) hω
      rw [hfun]
  have hGmeas_meas : Measurable Gmeas := by
    have hpairMeas : Measurable (fun f : D 1 ℝ =>
        (f, fun (b : Fin 2) (k : Fin q0) => codeMeas b k f)) := by
      refine measurable_id.prodMk ?_
      exact measurable_pi_iff.mpr fun b => measurable_pi_iff.mpr fun k => hcodeMeas b k
    exact hrec_cont.measurable.comp hpairMeas
  let H : D 1 ℝ → (D 1 ℝ × ((Fin q → Fin q → ℝ) × (Fin q → Fin q → ℝ))) :=
    fun f => (f, (fun i j : Fin q => pathLoopDist (1 / 2) f (z i) (z j),
      fun i j : Fin q => labelCovariance (1 / 3) f (z i) (z j)))
  have hGmeas_eq_H : ∀ f, NoNegJump f → Gmeas f = H f := by
    intro f hf
    simp only [Gmeas, H, recMap]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · funext i j
      change codeMeas (0 : Fin 2) (idx2 i j) f =
        pathLoopDist (1 / 2) f (z i) (z j)
      rw [← hcodeMeas_eq (0 : Fin 2) (idx2 i j) f hf, hpair i j,
        pathCode_zero_eq_pathLoopDist hf (z i) (z j)]
    · funext i j
      change (codeMeas (1 : Fin 2) (idx0 i) f + codeMeas (1 : Fin 2) (idx0 j) f -
        codeMeas (1 : Fin 2) (idx2 i j) f) / 2 =
        labelCovariance (1 / 3) f (z i) (z j)
      rw [← hcodeMeas_eq (1 : Fin 2) (idx0 i) f hf,
        ← hcodeMeas_eq (1 : Fin 2) (idx0 j) f hf,
        ← hcodeMeas_eq (1 : Fin 2) (idx2 i j) f hf, hzero i, hzero j, hpair i j]
      exact (NoNegJump.labelCovariance_eq_pathCode hf (z i) (z j)).symm
  have hH_meas : ∀ n, AEMeasurable H ((Q n).map Φ) := by
    intro n
    have hGH : Gmeas =ᵐ[((Q n).map Φ)] H := by
      filter_upwards [hjump_img n] with f hf
      exact hGmeas_eq_H f hf
    exact (aemeasurable_congr hGH).mp hGmeas_meas.aemeasurable
  have hH_meas' : AEMeasurable H (Q'.map Φ) := by
    have hGH : Gmeas =ᵐ[(Q'.map Φ)] H := by
      filter_upwards [hjump'_img] with f hf
      exact hGmeas_eq_H f hf
    exact (aemeasurable_congr hGH).mp hGmeas_meas.aemeasurable
  let Y := D 1 ℝ × ((Fin q → Fin q → ℝ) × (Fin q → Fin q → ℝ))
  let P' : ℕ → ProbabilityMeasure Y := fun n => ⟨((Q n).map Φ).map H, inferInstance⟩
  let Qp' : ProbabilityMeasure Y := ⟨(Q'.map Φ).map H, inferInstance⟩
  let R : ℕ → ProbabilityMeasure Y := fun n => ⟨(Q n).map (Gmeas ∘ Φ), inferInstance⟩
  let Rp : ProbabilityMeasure Y := ⟨Q'.map (Gmeas ∘ Φ), inferInstance⟩
  have hR_tendsto : Tendsto R atTop (𝓝 Rp) := by
    simpa only [R, Rp, Function.comp_def] using hGmeas.tendsto
  have hH_tendsto : Tendsto P' atTop (𝓝 Qp') := by
    have hmap_eq : ∀ n, ((Q n).map Φ).map Gmeas = (Q n).map (Gmeas ∘ Φ) := fun n =>
      Measure.map_map hGmeas_meas hΦm
    have hmap_eq' : (Q'.map Φ).map Gmeas = Q'.map (fun ω => Gmeas (Φ ω)) :=
      Measure.map_map hGmeas_meas hΦm
    have hH_eq_Gmeas : ∀ n, ((Q n).map Φ).map H = ((Q n).map Φ).map Gmeas := fun n =>
      Measure.map_congr (by
        filter_upwards [hjump_img n] with f hf
        exact (hGmeas_eq_H f hf).symm)
    have hH_eq_Gmeas' : (Q'.map Φ).map H = (Q'.map Φ).map Gmeas :=
      Measure.map_congr (by
        filter_upwards [hjump'_img] with f hf
        exact (hGmeas_eq_H f hf).symm)
    have hfun : ∀ n, R n = P' n := fun n =>
      Subtype.ext (((hH_eq_Gmeas n).trans (hmap_eq n)).symm)
    have hlim : Rp = Qp' :=
      Subtype.ext (((hH_eq_Gmeas').trans hmap_eq').symm)
    have h := hR_tendsto.congr hfun
    rwa [hlim] at h
  have hH : TendstoInDistribution (fun _ f => H f) atTop (fun f => H f)
      (fun n => (Q n).map Φ) (Q'.map Φ) :=
    ⟨hH_meas, hH_meas', hH_tendsto⟩
  simpa only [H] using hH

/-- In the setting of `tendstoInDistribution_pathCode_uniform`, if moreover the oscillation covers of the
paths `Φ f` are uniform, the labelled looptrees of the paths `Φ f` converge in law. -/
theorem labelledLooptreesConverge_of_isWordLimit {Φ : D 1 ℝ → D 1 ℝ} {Q : ℕ → Measure (D 1 ℝ)}
    {Q' : Measure (D 1 ℝ)} [∀ n, IsProbabilityMeasure (Q n)] [IsProbabilityMeasure Q']
    (hQ : ∀ n, IsWordLimit Φ (Q n))
    (hconv : TendstoInDistribution (fun _ f => f) atTop (fun f => f) Q Q')
    (hΦm : Measurable Φ) (hΦ : ∀ n, ∀ᵐ f ∂Q n, ContinuousAt Φ f) (hΦ' : ∀ᵐ f ∂Q', ContinuousAt Φ f)
    (hjump : ∀ n, ∀ᵐ f ∂Q n, NoNegJump (Φ f)) (hjump' : ∀ᵐ f ∂Q', NoNegJump (Φ f)) {K : ℝ}
    (hcover : ∀ (n : ℕ) (r : ℝ), 0 < r → r ≤ 1 → ∀ m : ℕ, 0 < m →
      (Q n).map Φ {f | ¬ OscCover f r (2 * m + 4)} ≤ ENNReal.ofReal (K / (m * r ^ 2))) :
    LabelledLooptreesConverge atTop (fun n => (Q n).map Φ) (Q'.map Φ) := by
  have hjump_img : ∀ n, ∀ᵐ f ∂((Q n).map Φ), NoNegJump f := fun n =>
    (ae_map_iff hΦm.aemeasurable measurableSet_noNegJump).mpr (hjump n)
  have hjump'_img : ∀ᵐ f ∂(Q'.map Φ), NoNegJump f :=
    (ae_map_iff hΦm.aemeasurable measurableSet_noNegJump).mpr hjump'
  exact labelledLooptreesConverge_of_codes (K := K) hjump_img hjump'_img hcover dense_univ
    (codesConverge_map_of_isWordLimit hQ hconv hΦm hΦ hΦ' hjump hjump')

end LevyMaps
