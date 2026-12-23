module

public import LevyMaps.Proofs.Levy.ExponentGrowth
public import LevyMaps.Proofs.Looptree.PathCover
public import LevyMaps.Proofs.Theorem11.Indices
public import LevyMaps.Proofs.Dimension.UpperBounds
public import LevyMaps.Proofs.Dimension.LowerBounds
public import Mathlib.Order.Interval.Set.OrdConnected

/-!
# Covers of a map from covers of its looptree
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory BGW BGW.Skorokhod
open scoped unitInterval NNReal ENNReal

private lemma mapCover_exists_fin_lt {τ : ℕ → ℝ} {x : ℝ} :
    ∀ {m : ℕ}, τ 0 ≤ x → x < τ m →
      ∃ i : Fin m, τ i.1 ≤ x ∧ x < τ (i.1 + 1)
  | 0, h0, hlt => (not_lt_of_ge h0 hlt).elim
  | m + 1, h0, hlt => by
      by_cases hxm : x < τ m
      · obtain ⟨i, h1, h2⟩ := mapCover_exists_fin_lt (τ := τ) h0 hxm
        exact ⟨i.castSucc, h1, h2⟩
      · exact ⟨Fin.last m, le_of_not_gt hxm, hlt⟩

private lemma mapCover_oscCover_nonneg_r {f : D 1 ℝ} {r : ℝ} {m : ℕ}
    (h : OscCover f r m) : 0 ≤ r := by
  rcases h with ⟨τ, hτ_mono, hτ0, hτm, hosc⟩
  have hex : ∃ i, i < m ∧ τ i < τ (i + 1) := by
    by_contra hno
    push Not at hno
    have hconst : ∀ i, i ≤ m → τ i = τ 0 := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
          have hi' : i < m := by omega
          have hle : τ i ≤ τ (i + 1) := hτ_mono (Nat.le_succ i)
          have heq : τ (i + 1) ≤ τ i := hno i hi'
          exact (le_antisymm heq hle).trans (ih (by omega))
    have hm0 : τ m = τ 0 := hconst m le_rfl
    rw [hτm, hτ0] at hm0
    exact zero_ne_one hm0.symm
  obtain ⟨i, hi, hlt⟩ := hex
  have hx0 : (0 : ℝ) ≤ τ i := by
    rw [← hτ0]
    exact hτ_mono (Nat.zero_le i)
  have hxle : τ i ≤ 1 := by
    rw [← hτm]
    exact hτ_mono hi.le
  have hxlt : τ i < 1 := by
    have hle := hτ_mono (Nat.succ_le_of_lt hi)
    rw [hτm] at hle
    exact lt_of_lt_of_le hlt hle
  let x : I := ⟨τ i, hx0, hxle⟩
  have hxmem : (x : ℝ) ∈ Ico (τ i) (τ (i + 1)) := ⟨le_rfl, hlt⟩
  have hos := hosc i hi x x hxmem hxmem
  have hnonneg2 : 0 ≤ 2 * r := by
    simpa using hos
  linarith

private lemma mapCover_pathImage_bddBelow (f : D 1 ℝ) (s t : I) :
    BddBelow (f '' Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma mapCover_pathImage_nonempty {f : D 1 ℝ} {s t : I} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty :=
  ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

private lemma mapCover_pathInf_le {f : D 1 ℝ} {s t u : I} (hu : u ∈ Icc s t) :
    pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (mapCover_pathImage_bddBelow f s t) ⟨u, hu, rfl⟩

private lemma mapCover_le_pathInf {f : D 1 ℝ} {s t : I} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ pathInf f s t := by
  unfold pathInf
  apply le_csInf (mapCover_pathImage_nonempty hst)
  rintro y ⟨u, hu, rfl⟩
  exact hc u hu

private lemma mapCover_nhdsLT_neBot_of_pos_path {r : I} (hr : (0 : I) < r) :
    NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

private lemma mapCover_f_add_leftLim_sub_pathInf_le {f : D 1 ℝ} {τ : ℕ → ℝ} {r : ℝ}
    {i : ℕ} {s t : I}
    (hosc : ∀ u v : I, τ i ≤ (u : ℝ) → (u : ℝ) < τ (i + 1) →
      τ i ≤ (v : ℝ) → (v : ℝ) < τ (i + 1) → |f u - f v| ≤ 2 * r)
    (hs : τ i ≤ (s : ℝ)) (httau : (t : ℝ) < τ (i + 1)) (hst : s < t) :
    f s + Function.leftLim f t - 2 * pathInf f s t ≤ 4 * r := by
  have hpiece : ∀ u ∈ Icc s t, τ i ≤ (u : ℝ) ∧ (u : ℝ) < τ (i + 1) := by
    intro u hu
    have hsu : (s : ℝ) ≤ (u : ℝ) := hu.1
    have hut : (u : ℝ) ≤ (t : ℝ) := hu.2
    exact ⟨hs.trans hsu, lt_of_le_of_lt hut httau⟩
  have hstau : (s : ℝ) < τ (i + 1) := lt_trans hst httau
  have hleft_inf : f s - 2 * r ≤ pathInf f s t := by
    apply mapCover_le_pathInf hst.le
    intro u hu
    have hupiece := hpiece u hu
    have habs := hosc s u hs hstau hupiece.1 hupiece.2
    have hle := (abs_le.mp habs).2
    linarith
  have hlim_inf : Function.leftLim f t - 2 * r ≤ pathInf f s t := by
    have htpos : (0 : I) < t := lt_of_le_of_lt (bot_le : (0 : I) ≤ s) hst
    have oscCoverNeBot : NeBot (𝓝[<] t) := mapCover_nhdsLT_neBot_of_pos_path htpos
    have htend : Tendsto (fun v : I => f v - 2 * r) (𝓝[<] t)
        (𝓝 (Function.leftLim f t - 2 * r)) :=
      ((isCadlag f).tendsto_nhdsLT_leftLim t).sub tendsto_const_nhds
    apply le_of_tendsto htend
    filter_upwards [Ioo_mem_nhdsLT hst] with v hv
    have hvpiece1 : τ i ≤ (v : ℝ) :=
      hs.trans (le_of_lt (show (s : ℝ) < (v : ℝ) from hv.1))
    have hvpiece2 : (v : ℝ) < τ (i + 1) := lt_trans hv.2 httau
    apply mapCover_le_pathInf hst.le
    intro u hu
    have hupiece := hpiece u hu
    have habs := hosc v u hvpiece1 hvpiece2 hupiece.1 hupiece.2
    have hle := (abs_le.mp habs).2
    linarith
  linarith

private theorem OscCover.exists_pathLoopDist_ordConnected_cover {f : D 1 ℝ} (hf : NoNegJump f)
    {a : ℝ} (ha : 0 ≤ a) {r : ℝ} {m : ℕ} (h : OscCover f r m) :
    ∃ c : Fin (m + 1) → Set I, (⋃ i, c i) = univ ∧
      (∀ i, (c i).OrdConnected) ∧
      ∀ i, ∀ s ∈ c i, ∀ t ∈ c i, pathLoopDist a f s t ≤ 4 * max 1 a * r := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := f) (a := a) hf ha
  have hr : 0 ≤ r := mapCover_oscCover_nonneg_r h
  rcases h with ⟨τ, hτ_mono, hτ0, hτm, hosc⟩
  classical
  let c : Fin (m + 1) → Set I := fun i =>
    if i.1 < m then {t : I | τ i.1 ≤ (t : ℝ) ∧ (t : ℝ) < τ (i.1 + 1)}
    else {t : I | (t : ℝ) = 1}
  have hself : ∀ x : I, pathLoopDist a f x x = 0 := by
    intro x
    rw [← hd]
    exact d.self x
  have hcomm : ∀ x y : I, pathLoopDist a f x y = pathLoopDist a f y x := by
    intro x y
    rw [← hd]
    exact d.comm x y
  have hmax : 0 ≤ max 1 a := le_trans zero_le_one (le_max_left 1 a)
  refine ⟨c, ?_, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx1 : (x : ℝ) = 1
    · refine ⟨⟨m, Nat.lt_succ_self m⟩, ?_⟩
      simpa [c] using hx1
    · have hxlt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 hx1
      have hxm : (x : ℝ) < τ m := by
        rw [hτm]
        exact hxlt
      have hx0 : τ 0 ≤ (x : ℝ) := by
        rw [hτ0]
        exact x.2.1
      obtain ⟨i, hi1, hi2⟩ := mapCover_exists_fin_lt (τ := τ) hx0 hxm
      refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
      have him : i.1 < m := i.2
      simp [c, him, hi1, hi2]
  · intro i
    rw [Set.ordConnected_iff]
    intro x hx y hy hxy z hz
    by_cases him : i.1 < m
    · have hxcell : τ i.1 ≤ (x : ℝ) ∧ (x : ℝ) < τ (i.1 + 1) := by
        simpa [c, him] using hx
      have hycell : τ i.1 ≤ (y : ℝ) ∧ (y : ℝ) < τ (i.1 + 1) := by
        simpa [c, him] using hy
      have hxz : (x : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz.1
      have hzy : (z : ℝ) ≤ (y : ℝ) := by exact_mod_cast hz.2
      have hzlo : τ i.1 ≤ (z : ℝ) := le_trans hxcell.1 hxz
      have hzhi : (z : ℝ) < τ (i.1 + 1) := lt_of_le_of_lt hzy hycell.2
      simpa [c, him] using And.intro hzlo hzhi
    · have hx1 : (x : ℝ) = 1 := by simpa [c, him] using hx
      have hxz : (x : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz.1
      have hzle : (z : ℝ) ≤ 1 := z.2.2
      have hz1 : (z : ℝ) = 1 := le_antisymm hzle (by linarith)
      simpa [c, him] using hz1
  · intro i s hs t ht
    by_cases him : i.1 < m
    · have hcell : ∀ x ∈ c i, τ i.1 ≤ (x : ℝ) ∧ (x : ℝ) < τ (i.1 + 1) := by
        intro x hx
        simpa [c, him] using hx
      have hbound : ∀ {s t : I}, s ∈ c i → t ∈ c i → s < t →
          pathLoopDist a f s t ≤ 4 * max 1 a * r := by
        intro s t hs ht hst
        obtain ⟨hslo, _⟩ := hcell s hs
        obtain ⟨_, hthi⟩ := hcell t ht
        have hkey : f s + Function.leftLim f t - 2 * pathInf f s t ≤ 4 * r :=
          mapCover_f_add_leftLim_sub_pathInf_le (f := f) (τ := τ) (r := r) (i := i.1)
            (s := s) (t := t)
            (fun u v hu1 hu2 hv1 hv2 =>
              hosc i.1 him u v ⟨hu1, hu2⟩ ⟨hv1, hv2⟩)
            hslo hthi hst
        have hle := NoNegJump.pathLoopDist_le (f := f) hf (a := a) ha hst
        calc
          pathLoopDist a f s t ≤
              max 1 a * (f s + Function.leftLim f t - 2 * pathInf f s t) := hle
          _ ≤ max 1 a * (4 * r) := mul_le_mul_of_nonneg_left hkey hmax
          _ = 4 * max 1 a * r := by ring
      by_cases hst : s = t
      · subst t
        rw [hself s]
        exact mul_nonneg (mul_nonneg (by norm_num) hmax) hr
      · rcases lt_or_gt_of_ne hst with hlt | hgt
        · exact hbound hs ht hlt
        · rw [hcomm s t]
          exact hbound ht hs hgt
    · have hcell_one : ∀ x ∈ c i, (x : ℝ) = 1 := by
        intro x hx
        simpa [c, him] using hx
      have hs1 : (s : ℝ) = 1 := hcell_one s hs
      have ht1 : (t : ℝ) = 1 := hcell_one t ht
      have hst : s = t := Subtype.ext (hs1.trans ht1.symm)
      subst t
      rw [hself s]
      exact mul_nonneg (mul_nonneg (by norm_num) hmax) hr

private lemma pathLoopDist_nonneg_of_noNegJump {f : D 1 ℝ} (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a)
    (s t : I) : 0 ≤ pathLoopDist a f s t := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := f) (a := a) hf ha
  rw [← hd, ← CodedMetricMeasure.dist_project]
  exact dist_nonneg

private lemma mapCover_kernel_div_sq_antitone {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    LevyKernel.kernel v / v ^ 2 ≤ LevyKernel.kernel u / u ^ 2 := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  let f : ℝ → ℝ := fun x => LevyKernel.kernel x / x ^ 2
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt f ((2 - x - (x + 2) * Real.exp (-x)) / x ^ 3) x := by
    intro x hx
    have hxpos : 0 < x := hx
    have hk : HasDerivAt LevyKernel.kernel (1 - Real.exp (-x)) x := by
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (-Real.exp (-x)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).neg
      have h2 : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
      have h := (h1.sub_const 1).add h2
      change HasDerivAt (fun y : ℝ => Real.exp (-y) - 1 + y) (1 - Real.exp (-x)) x
      convert h using 1
      ring
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hq := hk.div hsq (pow_ne_zero 2 (ne_of_gt hxpos))
    convert hq using 1
    unfold LevyKernel.kernel
    field_simp [ne_of_gt hxpos]
    ring
  have hderiv_nonpos : ∀ x ∈ Ioi (0 : ℝ),
      (2 - x - (x + 2) * Real.exp (-x)) / x ^ 3 ≤ 0 := by
    intro x hx
    have hxpos : 0 < x := hx
    have hnum : 2 - x - (x + 2) * Real.exp (-x) ≤ 0 := by
      by_cases hx2 : x < 2
      · have hex := Real.exp_le_two_add_div_two_sub hxpos.le hx2
        have hmul := mul_le_mul_of_nonneg_right hex (Real.exp_pos (-x)).le
        have hleft : Real.exp x * Real.exp (-x) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        rw [hleft] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2 - x by linarith)
        have heq : (2 - x) * ((2 + x) / (2 - x) * Real.exp (-x)) =
            (2 + x) * Real.exp (-x) := by
          field_simp [ne_of_gt (show 0 < 2 - x by linarith)]
        rw [heq] at hmul2
        linarith
      · have hnonneg : 0 ≤ (x + 2) * Real.exp (-x) :=
          mul_nonneg (by linarith) (Real.exp_pos (-x)).le
        linarith
    exact div_nonpos_of_nonpos_of_nonneg hnum (pow_nonneg hxpos.le 3)
  have hanti : AntitoneOn f (Ioi (0 : ℝ)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact (LevyKernel.continuous_kernel.continuousOn.div (continuous_id.pow 2).continuousOn
        (fun x hx => pow_ne_zero 2 (ne_of_gt hx)))
    · intro x hx
      have hx' : x ∈ Ioi (0 : ℝ) := interior_subset hx
      exact (hderiv x hx').differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Ioi (0 : ℝ) := interior_subset hx
      rw [(hderiv x hx').deriv]
      exact hderiv_nonpos x hx' 
  exact hanti hu hv huv

private lemma mapCover_kernel_mul_le_sq_mul {c u : ℝ} (hc : 1 ≤ c) (hu : 0 ≤ u) :
    LevyKernel.kernel (c * u) ≤ c ^ 2 * LevyKernel.kernel u := by
  rcases eq_or_lt_of_le hu with h0 | hu_pos
  · subst u
    simp [LevyKernel.kernel]
  · have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hcu : 0 < c * u := mul_pos hcpos hu_pos
    have hle := mapCover_kernel_div_sq_antitone hu_pos (le_mul_of_one_le_left hu_pos.le hc)
    have h' := (div_le_iff₀ (sq_pos_of_pos hcu)).mp hle
    calc
      LevyKernel.kernel (c * u) ≤ LevyKernel.kernel u / u ^ 2 * (c * u) ^ 2 := h'
      _ = c ^ 2 * LevyKernel.kernel u := by
        field_simp [ne_of_gt hu_pos]

private lemma exists_psi_linear_and_dilation {T : LevyTriple} (hT : T.Admissible) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ q : ℝ, L ≤ q →
      |T.d| * q ≤ T.psi q ∧
        ∀ c : ℝ, 1 ≤ c → T.psi (c * q) ≤ 2 * c ^ 2 * T.psi q := by
  have hsupp : ∀ᵐ r ∂T.π, 0 ≤ r := by
    have h : ∀ᵐ r ∂T.π, r ∉ Iic (0 : ℝ) :=
      measure_eq_zero_iff_ae_notMem.mp hT.measure_Iic_zero
    filter_upwards [h] with r hr
    exact (not_le.mp hr).le
  have hdiv := tendsto_psi_div_atTop hT
  have hev : ∀ᶠ q : ℝ in atTop, |T.d| ≤ T.psi q / q :=
    hdiv.eventually (eventually_ge_atTop (|T.d|))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨L0, hL0⟩ := hev
  refine ⟨max 1 L0, le_max_left _ _, ?_⟩
  intro q hq
  have hq1 : 1 ≤ q := le_trans (le_max_left _ _) hq
  have hqpos : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hlin : |T.d| * q ≤ T.psi q := by
    have h := hL0 q (le_trans (le_max_right _ _) hq)
    rw [le_div_iff₀ hqpos] at h
    exact h
  refine ⟨hlin, ?_⟩
  intro c hc
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have hcq0 : 0 ≤ c * q := mul_nonneg hcpos.le hqpos.le
  have hIq : Integrable (fun r => LevyKernel.kernel (q * r)) T.π :=
    LevyKernel.integrable_kernel_mul hqpos.le hsupp hT.integrable_min
  have hIcq : Integrable (fun r => LevyKernel.kernel ((c * q) * r)) T.π :=
    LevyKernel.integrable_kernel_mul hcq0 hsupp hT.integrable_min
  have hJ : ∫ r, LevyKernel.kernel ((c * q) * r) ∂T.π ≤
      c ^ 2 * ∫ r, LevyKernel.kernel (q * r) ∂T.π := by
    have hIc2 : Integrable (fun r => c ^ 2 * LevyKernel.kernel (q * r)) T.π :=
      hIq.const_mul (c ^ 2)
    have hle := integral_mono_ae hIcq hIc2 (by
      filter_upwards [hsupp] with r hr
      have harg : (c * q) * r = c * (q * r) := by ring
      rw [harg]
      exact mapCover_kernel_mul_le_sq_mul hc (mul_nonneg hqpos.le hr))
    rw [integral_const_mul] at hle
    exact hle
  have hpsi_cq : T.psi (c * q) + T.d * (c * q) =
      T.β * (c * q) ^ 2 + ∫ r, LevyKernel.kernel ((c * q) * r) ∂T.π := by
    simp [LevyTriple.psi, LaplaceExponent.tripletExponent, LaplaceExponent.jumpPart]
    ring
  have hpsi_q : T.psi q + T.d * q =
      T.β * q ^ 2 + ∫ r, LevyKernel.kernel (q * r) ∂T.π := by
    simp [LevyTriple.psi, LaplaceExponent.tripletExponent, LaplaceExponent.jumpPart]
    ring
  have hmain : T.psi (c * q) + T.d * (c * q) ≤ c ^ 2 * (T.psi q + T.d * q) := by
    rw [hpsi_cq, hpsi_q]
    have hbeta : T.β * (c * q) ^ 2 = c ^ 2 * (T.β * q ^ 2) := by ring
    rw [hbeta]
    have hmulJ := mul_le_mul_of_nonneg_left hJ (sq_nonneg c)
    linarith
  have hc2c : 0 ≤ c ^ 2 - c := by
    have : c ≤ c ^ 2 := by
      have hcc : 1 ≤ c := hc
      nlinarith
    linarith
  have hc2le : c ^ 2 - c ≤ c ^ 2 := by linarith
  have hdrift : T.d * (c ^ 2 - c) * q ≤ |T.d| * c ^ 2 * q := by
    have h1 : T.d * (c ^ 2 - c) * q ≤ |T.d| * (c ^ 2 - c) * q := by
      have := mul_le_mul_of_nonneg_right (le_abs_self T.d) hc2c
      have := mul_le_mul_of_nonneg_right this hqpos.le
      linarith
    have h2 : |T.d| * (c ^ 2 - c) * q ≤ |T.d| * c ^ 2 * q := by
      have := mul_le_mul_of_nonneg_right hc2le (abs_nonneg T.d)
      have := mul_le_mul_of_nonneg_right this hqpos.le
      linarith
    exact le_trans h1 h2
  have hdrift2 : |T.d| * c ^ 2 * q ≤ c ^ 2 * T.psi q := by
    rw [show |T.d| * c ^ 2 * q = c ^ 2 * (|T.d| * q) by ring]
    exact mul_le_mul_of_nonneg_left hlin (sq_nonneg c)
  have hmain' : T.psi (c * q) ≤ c ^ 2 * T.psi q + T.d * (c ^ 2 - c) * q := by
    have h := hmain
    have hd : c ^ 2 * (T.psi q + T.d * q) - T.d * (c * q) =
        c ^ 2 * T.psi q + T.d * (c ^ 2 - c) * q := by ring
    linarith
  linarith

private lemma coveringNumber_le_of_ordConnected_oscCover {f : D 1 ℝ} (hf : NoNegJump f)
    {a : ℝ} (ha : 0 ≤ a) {z : I → ℝ} {b K r : ℝ} {m : ℕ}
    (hb : 0 < b) (hK_nonneg : 0 ≤ K)
    (hK : ∀ s t : I, |z s - z t| ≤ K * pathLoopDist a f s t ^ b)
    (d : CodedMetricMeasure.ContinuousPseudometric I)
    (hd : ∀ s t : I, s ≤ t → ∀ m : ℝ, (∀ u ∈ Icc s t, m ≤ z u) →
      d.distance s t ≤ z s + z t - 2 * m)
    (hosc : OscCover f r m) :
    Metric.coveringNumber (Real.toNNReal (3 * K * (4 * max 1 a * r) ^ b))
      (univ : Set (CodedMetricMeasure.Space d)) ≤ (m + 1 : ℕ∞) := by
  classical
  obtain ⟨c, hcuniv, hcord, hcdiam⟩ :=
    OscCover.exists_pathLoopDist_ordConnected_cover hf ha hosc
  have hr : 0 ≤ r := mapCover_oscCover_nonneg_r hosc
  have hA : 0 ≤ max 1 a := le_trans zero_le_one (le_max_left 1 a)
  have hB : 0 ≤ 4 * max 1 a * r := mul_nonneg (mul_nonneg (by norm_num) hA) hr
  have hR_nonneg : 0 ≤ 3 * K * (4 * max 1 a * r) ^ b :=
    mul_nonneg (mul_nonneg (by norm_num) hK_nonneg) (Real.rpow_nonneg hB b)
  have hρ_nonneg : ∀ s t : I, 0 ≤ pathLoopDist a f s t :=
    pathLoopDist_nonneg_of_noNegJump hf ha
  have hpiece_d : ∀ i, ∀ s ∈ c i, ∀ t ∈ c i,
      d.distance s t ≤ 3 * K * (4 * max 1 a * r) ^ b := by
    intro i s hs t ht
    let B := 4 * max 1 a * r
    let C := K * B ^ b
    have hB_nonneg : 0 ≤ B := hB
    have hC_nonneg : 0 ≤ C := mul_nonneg hK_nonneg (Real.rpow_nonneg hB_nonneg b)
    have hle_pair : ∀ u ∈ c i, ∀ v ∈ c i, |z u - z v| ≤ C := by
      intro u hu v hv
      have hρ := hcdiam i u hu v hv
      have hpow := Real.rpow_le_rpow (hρ_nonneg u v) hρ hb.le
      exact (hK u v).trans (mul_le_mul_of_nonneg_left hpow hK_nonneg)
    have hbound : ∀ (u v : I), u ∈ c i → v ∈ c i → u ≤ v →
        d.distance u v ≤ 3 * C := by
      intro u v hu hv huv
      have hmin : ∀ x ∈ Icc u v, z u - C ≤ z x := by
        intro x hx
        have hxmem : x ∈ c i := (hcord i).out hu hv hx
        have habs := hle_pair u hu x hxmem
        have hbound := (abs_le.mp habs).2
        linarith
      have hd_uv := hd u v huv (z u - C) hmin
      have huv_abs := hle_pair u hu v hv
      have hvu : z v - z u ≤ C := by
        have hlow := (abs_le.mp huv_abs).1
        linarith
      have hrew : z u + z v - 2 * (z u - C) = (z v - z u) + 2 * C := by ring
      rw [hrew] at hd_uv
      linarith
    rcases le_total s t with hst | hts
    · have := hbound s t hs ht hst
      calc
        d.distance s t ≤ 3 * C := this
        _ = 3 * K * B ^ b := by dsimp [C]; ring
        _ = 3 * K * (4 * max 1 a * r) ^ b := rfl
    · rw [d.comm s t]
      have := hbound t s ht hs hts
      calc
        d.distance t s ≤ 3 * C := this
        _ = 3 * K * B ^ b := by dsimp [C]; ring
        _ = 3 * K * (4 * max 1 a * r) ^ b := rfl
  let Rreal : ℝ := 3 * K * (4 * max 1 a * r) ^ b
  let R : ℝ≥0 := Real.toNNReal Rreal
  have hRcoe : (R : ℝ) = Rreal := Real.coe_toNNReal Rreal hR_nonneg
  let center : Fin (m + 1) → I := fun i =>
    if h : (c i).Nonempty then Classical.choose h else 0
  have hcenter_spec : ∀ i, (c i).Nonempty → center i ∈ c i := by
    intro i hi
    simp only [center, dite_eq_left hi]
    exact Classical.choose_spec hi
  let Cset : Set (CodedMetricMeasure.Space d) :=
    Set.range fun i : Fin (m + 1) => CodedMetricMeasure.project d (center i)
  have hcover : Metric.IsCover R univ Cset := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    intro x _
    obtain ⟨t, rfl⟩ := CodedMetricMeasure.project_surjective d x
    have htunion : t ∈ ⋃ i, c i := by
      rw [hcuniv]
      exact Set.mem_univ t
    obtain ⟨i, hti⟩ := Set.mem_iUnion.mp htunion
    have hne : (c i).Nonempty := ⟨t, hti⟩
    have hci : center i ∈ c i := hcenter_spec i hne
    have hdist_real : d.distance t (center i) ≤ Rreal := hpiece_d i t hti (center i) hci
    have hdist : dist (CodedMetricMeasure.project d t)
        (CodedMetricMeasure.project d (center i)) ≤ (R : ℝ) := by
      change d.distance t (center i) ≤ (R : ℝ)
      rw [hRcoe]
      exact hdist_real
    apply Set.mem_iUnion.mpr
    refine ⟨CodedMetricMeasure.project d (center i), ?_⟩
    apply Set.mem_iUnion.mpr
    refine ⟨?_, hdist⟩
    exact ⟨i, rfl⟩
  have hrange : Cset.encard ≤ (m + 1 : ℕ) := by
    dsimp only [Cset]
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans_eq (by simp)
  calc
    Metric.coveringNumber R (univ : Set (CodedMetricMeasure.Space d))
        ≤ Cset.encard := hcover.coveringNumber_le_encard (Set.subset_univ Cset)
    _ ≤ (m + 1 : ℕ) := hrange


private lemma mapCover_inv_two_pow_eq_rpow_neg (k : ℕ) :
    (2 : ℝ)⁻¹ ^ k = (2 : ℝ) ^ (-(k : ℝ)) := by
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) k]
  rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

private lemma mapCover_inv_two_pow_rpow (k : ℕ) (b : ℝ) :
    ((2 : ℝ)⁻¹ ^ k) ^ b = (2 : ℝ) ^ (-((k : ℝ) * b)) := by
  rw [← Real.rpow_natCast ((2 : ℝ)⁻¹) k]
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹) (k : ℝ) b]
  rw [Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]

/-- Let `z` be Hölder continuous of every order `b < 1/2` for the looptree distance coded by `e`, and let `d` be
a pseudo-distance with `d(s,t) ≤ z(s) + z(t) - 2 min_{[s,t]} z` for `s ≤ t`. If for every `δ > 0`, for large `n`,
`e` has at most `2^{nδ} ψ(2ⁿ)` pieces with oscillation at most `2 · 2⁻ⁿ`, then for every `δ > 0`, for large `n`,
the space coded by `d` is covered by at most `2^{nδ} ψ(2^{2n})` balls of radius `4 · 2⁻ⁿ`. -/
theorem coveringNumber_le_of_holder {T : LevyTriple} (hT : T.Admissible) {e : D 1 ℝ} (he : NoNegJump e)
    {a : ℝ} (ha : 0 ≤ a)
    (hcov : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (m : ℝ) + 1 ≤ (2 : ℝ) ^ (n * δ) * T.psi ((2 : ℝ) ^ n) ∧ OscCover e ((2 : ℝ)⁻¹ ^ n) m)
    {z : I → ℝ} (hz : ∀ b : ℝ, 0 < b → b < 1 / 2 →
      ∃ K : ℝ, ∀ s t : I, |z s - z t| ≤ K * pathLoopDist a e s t ^ b)
    (d : CodedMetricMeasure.ContinuousPseudometric I)
    (hd : ∀ s t : I, s ≤ t → ∀ m : ℝ, (∀ u ∈ Icc s t, m ≤ z u) → d.distance s t ≤ z s + z t - 2 * m)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop,
      (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n) (univ : Set (CodedMetricMeasure.Space d)) : ℝ≥0∞) ≤
        ENNReal.ofReal ((2 : ℝ) ^ (n * δ) * T.psi ((2 : ℝ) ^ (2 * n))) := by
  let lam : ℝ := min 1 (δ / 8)
  have hlam_pos : 0 < lam := by
    dsimp [lam]
    exact lt_min zero_lt_one (by positivity)
  have hlam_le1 : lam ≤ 1 := min_le_left _ _
  have h2lam : 2 * lam ≤ δ / 4 := by
    have h := min_le_right (1 : ℝ) (δ / 8)
    dsimp [lam]
    linarith
  let b : ℝ := (1 / (2 + lam) + 1 / 2) / 2
  have h2lam_pos : 0 < 2 + lam := by linarith
  have hb_pos : 0 < b := by
    dsimp [b]
    have h1 : 0 < 1 / (2 + lam) := by positivity
    linarith
  have hb_lt : b < 1 / 2 := by
    dsimp [b]
    have h1 : 1 / (2 + lam) < 1 / 2 := by
      rw [div_lt_iff₀ h2lam_pos]
      linarith
    linarith
  have hb_growth : 1 < (2 + lam) * b := by
    dsimp [b]
    field_simp [ne_of_gt h2lam_pos]
    linarith
  let δ' : ℝ := δ / 12
  have hδ'pos : 0 < δ' := by dsimp [δ']; positivity
  obtain ⟨K0, hK0⟩ := hz b hb_pos hb_lt
  let K : ℝ := max K0 0
  have hK_nonneg : 0 ≤ K := le_max_right _ _
  have hK : ∀ s t : I, |z s - z t| ≤ K * pathLoopDist a e s t ^ b := by
    intro s t
    have hpow_nonneg : 0 ≤ pathLoopDist a e s t ^ b :=
      Real.rpow_nonneg (pathLoopDist_nonneg_of_noNegJump he ha s t) b
    exact (hK0 s t).trans (mul_le_mul_of_nonneg_right (le_max_left K0 0) hpow_nonneg)
  obtain ⟨Lpsi, hLpsi1, hpsi_prop⟩ := exists_psi_linear_and_dilation hT
  let N : ℕ → ℕ := fun n => Nat.ceil ((2 + lam) * (n : ℝ))
  have hN_tendsto : Tendsto N atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_id
    have h1 : (n : ℝ) ≤ (2 + lam) * (n : ℝ) := by
      have hlamn : 0 ≤ lam * (n : ℝ) := mul_nonneg hlam_pos.le (by positivity)
      nlinarith
    have h2 : (n : ℝ) ≤ ((N n : ℕ) : ℝ) := le_trans h1 (Nat.le_ceil _)
    exact_mod_cast h2
  have hcovN : ∀ᶠ n : ℕ in atTop, ∃ m : ℕ,
      (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((N n : ℝ) * δ') * T.psi ((2 : ℝ) ^ (N n)) ∧
        OscCover e ((2 : ℝ)⁻¹ ^ (N n)) m :=
    hN_tendsto.eventually (hcov δ' hδ'pos)
  let C0 : ℝ := 3 * K * (4 * max 1 a) ^ b
  have h4A : 0 ≤ 4 * max 1 a :=
    mul_nonneg (by norm_num) (le_trans zero_le_one (le_max_left 1 a))
  have hC0_nonneg : 0 ≤ C0 :=
    mul_nonneg (mul_nonneg (by norm_num) hK_nonneg) (Real.rpow_nonneg h4A b)
  let η : ℝ := (2 + lam) * b - 1
  have hη_pos : 0 < η := by
    dsimp [η]
    linarith
  have hsmall : ∀ᶠ n : ℕ in atTop, C0 * (2 : ℝ) ^ (-((n : ℝ) * η)) ≤ 4 := by
    let r0 : ℝ := (2 : ℝ) ^ (-η)
    have hr0_nonneg : 0 ≤ r0 := Real.rpow_nonneg (by norm_num) _
    have hr0_lt_one : r0 < 1 := by
      dsimp [r0]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hlim : Tendsto (fun n : ℕ => C0 * r0 ^ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hr0_nonneg hr0_lt_one).const_mul C0
    have hev := hlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 4 by norm_num))
    filter_upwards [hev] with n hn
    have hpow : (2 : ℝ) ^ (-((n : ℝ) * η)) = r0 ^ n := by
      dsimp [r0]
      rw [show -((n : ℝ) * η) = (-η) * (n : ℝ) by ring]
      exact Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-η) n
    rw [hpow]
    exact hn.le
  have hradius : ∀ᶠ n : ℕ in atTop,
      C0 * ((2 : ℝ)⁻¹ ^ (N n)) ^ b ≤ 4 * ((2 : ℝ)⁻¹) ^ n := by
    filter_upwards [hsmall] with n hn
    have hNge_real : (2 + lam) * (n : ℝ) ≤ (N n : ℝ) := Nat.le_ceil _
    have hNb : η * (n : ℝ) ≤ (N n : ℝ) * b - (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hNge_real hb_pos.le
      dsimp [η]
      nlinarith
    have hexp_le : (n : ℝ) - (N n : ℝ) * b ≤ -((n : ℝ) * η) := by linarith
    have hpow_le : (2 : ℝ) ^ ((n : ℝ) - (N n : ℝ) * b) ≤
        (2 : ℝ) ^ (-((n : ℝ) * η)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
    have hmul_le : C0 * (2 : ℝ) ^ ((n : ℝ) - (N n : ℝ) * b) ≤
        C0 * (2 : ℝ) ^ (-((n : ℝ) * η)) :=
      mul_le_mul_of_nonneg_left hpow_le hC0_nonneg
    have hmain : C0 * (2 : ℝ) ^ ((n : ℝ) - (N n : ℝ) * b) ≤ 4 :=
      hmul_le.trans hn
    have hpowN : ((2 : ℝ)⁻¹ ^ (N n)) ^ b = (2 : ℝ) ^ (-((N n : ℝ) * b)) :=
      mapCover_inv_two_pow_rpow (N n) b
    have hpow_n : ((2 : ℝ)⁻¹) ^ n = (2 : ℝ) ^ (-(n : ℝ)) :=
      mapCover_inv_two_pow_eq_rpow_neg n
    have hcombine : (2 : ℝ) ^ ((n : ℝ) - (N n : ℝ) * b) * (2 : ℝ) ^ (-(n : ℝ)) =
        (2 : ℝ) ^ (-((N n : ℝ) * b)) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1
      ring
    have hA : (C0 * (2 : ℝ) ^ ((n : ℝ) - (N n : ℝ) * b)) * (2 : ℝ) ^ (-(n : ℝ)) =
        C0 * (2 : ℝ) ^ (-((N n : ℝ) * b)) := by
      rw [mul_assoc, hcombine]
    calc
      C0 * ((2 : ℝ)⁻¹ ^ (N n)) ^ b
          = C0 * (2 : ℝ) ^ (-((N n : ℝ) * b)) := by rw [hpowN]
      _ = (C0 * (2 : ℝ) ^ ((n : ℝ) - (N n : ℝ) * b)) * (2 : ℝ) ^ (-(n : ℝ)) := hA.symm
      _ ≤ 4 * (2 : ℝ) ^ (-(n : ℝ)) :=
          mul_le_mul_of_nonneg_right hmain (Real.rpow_nonneg (by norm_num) _)
      _ = 4 * ((2 : ℝ)⁻¹) ^ n := by rw [hpow_n]
  have hN_upper : ∀ n : ℕ, (N n : ℝ) < (2 + lam) * (n : ℝ) + 1 := fun n =>
    Nat.ceil_lt_add_one (mul_nonneg h2lam_pos.le (by positivity))
  obtain ⟨Nc, hNc⟩ := exists_nat_gt ((δ / 12 + 3) / (δ / 2))
  have hcoeff : ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ ((N n : ℝ) * δ') * (2 * ((2 : ℝ) ^ ((N n : ℝ) - 2 * (n : ℝ))) ^ 2) ≤
        (2 : ℝ) ^ ((n : ℝ) * δ) := by
    filter_upwards [eventually_ge_atTop Nc] with n hn
    let dN : ℝ := (N n : ℝ) - 2 * (n : ℝ)
    change (2 : ℝ) ^ ((N n : ℝ) * δ') * (2 * ((2 : ℝ) ^ dN) ^ 2) ≤
      (2 : ℝ) ^ ((n : ℝ) * δ)
    have hNge : (2 + lam) * (n : ℝ) ≤ (N n : ℝ) := Nat.le_ceil _
    have hdiff_le : dN ≤ lam * (n : ℝ) + 1 := by
      have h := hN_upper n
      dsimp [dN]
      linarith
    have hlamn_le : lam * (n : ℝ) ≤ (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hlam_le1 (Nat.cast_nonneg n)
    have hNle3 : (N n : ℝ) ≤ 3 * (n : ℝ) + 1 := by
      have h := hN_upper n
      nlinarith
    have hNδ : (N n : ℝ) * δ' ≤ (3 * (n : ℝ) + 1) * δ' :=
      mul_le_mul_of_nonneg_right hNle3 hδ'pos.le
    have h3δ' : 3 * δ' = δ / 4 := by dsimp [δ']; ring
    have hsum : 3 * δ' + 2 * lam ≤ δ / 2 := by linarith
    have hA_le : (N n : ℝ) * δ' + 2 * dN ≤ (δ / 2) * (n : ℝ) + δ / 12 + 2 := by
      have h2dN : 2 * dN ≤ 2 * (lam * (n : ℝ) + 1) := by linarith
      have hprod : (3 * δ' + 2 * lam) * (n : ℝ) ≤ (δ / 2) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsum (by positivity)
      have hexpand : (3 * (n : ℝ) + 1) * δ' + 2 * (lam * (n : ℝ) + 1) =
          (3 * δ' + 2 * lam) * (n : ℝ) + δ' + 2 := by ring
      have hδ'val : δ' = δ / 12 := rfl
      nlinarith [hNδ, h2dN, hprod, hexpand]
    have hn_gt : (δ / 12 + 3) / (δ / 2) < (n : ℝ) :=
      lt_of_lt_of_le hNc (by exact_mod_cast hn)
    have hn_big : δ / 12 + 3 ≤ (n : ℝ) * (δ / 2) := by
      have hpos : 0 < δ / 2 := by linarith
      rw [div_lt_iff₀ hpos] at hn_gt
      exact hn_gt.le
    let Aexp : ℝ := (N n : ℝ) * δ' + 2 * dN
    have hA_plus : Aexp + 1 ≤ (n : ℝ) * δ := by
      dsimp [Aexp]
      nlinarith [hA_le, hn_big]
    have hc_sq : ((2 : ℝ) ^ dN) ^ 2 = (2 : ℝ) ^ (2 * dN) := by
      calc
        ((2 : ℝ) ^ dN) ^ 2 = ((2 : ℝ) ^ dN) ^ (2 : ℝ) :=
          (Real.rpow_natCast ((2 : ℝ) ^ dN) 2).symm
        _ = (2 : ℝ) ^ (dN * 2) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) dN 2).symm
        _ = (2 : ℝ) ^ (2 * dN) := by congr 1; ring
    have hcoef_eq :
        (2 : ℝ) ^ ((N n : ℝ) * δ') * (2 * ((2 : ℝ) ^ dN) ^ 2) =
          2 * (2 : ℝ) ^ Aexp := by
      rw [hc_sq]
      have hadd : (2 : ℝ) ^ ((N n : ℝ) * δ') * (2 : ℝ) ^ (2 * dN) =
          (2 : ℝ) ^ Aexp := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      calc
        (2 : ℝ) ^ ((N n : ℝ) * δ') * (2 * (2 : ℝ) ^ (2 * dN))
            = 2 * ((2 : ℝ) ^ ((N n : ℝ) * δ') * (2 : ℝ) ^ (2 * dN)) := by ring
        _ = 2 * (2 : ℝ) ^ Aexp := by rw [hadd]
    have hcoef_bound : 2 * (2 : ℝ) ^ Aexp ≤ (2 : ℝ) ^ ((n : ℝ) * δ) := by
      have hstep : 2 * (2 : ℝ) ^ Aexp = (2 : ℝ) ^ (Aexp + 1) := by
        calc
          (2 : ℝ) * (2 : ℝ) ^ Aexp = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ Aexp := by
            rw [Real.rpow_one]
          _ = (2 : ℝ) ^ ((1 : ℝ) + Aexp) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          _ = (2 : ℝ) ^ (Aexp + 1) := by
            congr 1
            ring
      rw [hstep]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hA_plus
    calc
      (2 : ℝ) ^ ((N n : ℝ) * δ') * (2 * ((2 : ℝ) ^ dN) ^ 2)
          = 2 * (2 : ℝ) ^ Aexp := hcoef_eq
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * δ) := hcoef_bound
  have hq_ge : ∀ᶠ n : ℕ in atTop, Lpsi ≤ (2 : ℝ) ^ (2 * n) := by
    have ht : Tendsto (fun n : ℕ => (2 : ℝ) ^ (2 * n)) atTop atTop := by
      have h : Tendsto (fun n : ℕ => ((2 : ℝ) ^ 2) ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < (2 : ℝ) ^ 2)
      simpa [pow_mul] using h
    exact ht.eventually_ge_atTop Lpsi
  filter_upwards [hcovN, hradius, hcoeff, hq_ge] with n hcov_n hrad hcoeff_n hqL
  obtain ⟨m, hm, hosc⟩ := hcov_n
  let r : ℝ := (2 : ℝ)⁻¹ ^ (N n)
  let Rreal : ℝ := 3 * K * (4 * max 1 a * r) ^ b
  have hR_eq : Rreal = C0 * r ^ b := by
    dsimp [Rreal, C0, r]
    have hr_nonneg : 0 ≤ (2 : ℝ)⁻¹ ^ (N n) := pow_nonneg (by norm_num) _
    rw [Real.mul_rpow h4A hr_nonneg]
    ring
  have hR_nonneg : 0 ≤ Rreal := by
    rw [hR_eq]
    exact mul_nonneg hC0_nonneg (Real.rpow_nonneg (pow_nonneg (by norm_num) _) b)
  have hRle_real : Rreal ≤ 4 * ((2 : ℝ)⁻¹) ^ n := by
    rw [hR_eq]
    exact hrad
  have hRleNN : Real.toNNReal Rreal ≤ 4 * (2 : ℝ≥0)⁻¹ ^ n := by
    rw [← NNReal.coe_le_coe]
    rw [Real.coe_toNNReal Rreal hR_nonneg]
    have hcast : ((4 * (2 : ℝ≥0)⁻¹ ^ n : ℝ≥0) : ℝ) = 4 * ((2 : ℝ)⁻¹) ^ n := by
      simp
    rw [hcast]
    exact hRle_real
  have hcover_num :=
    coveringNumber_le_of_ordConnected_oscCover he ha hb_pos hK_nonneg hK d hd hosc
  have hmono :
      Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n)
          (univ : Set (CodedMetricMeasure.Space d)) ≤
        Metric.coveringNumber (Real.toNNReal Rreal)
          (univ : Set (CodedMetricMeasure.Space d)) :=
    Metric.coveringNumber_anti hRleNN
  let q : ℝ := (2 : ℝ) ^ (2 * n)
  have hqL_use : Lpsi ≤ q := hqL
  have hq_linear := (hpsi_prop q hqL_use).1
  have hq_nonneg : 0 ≤ T.psi q :=
    le_trans (mul_nonneg (abs_nonneg T.d) (by positivity : 0 ≤ q)) hq_linear
  let c : ℝ := (2 : ℝ) ^ ((N n : ℝ) - 2 * (n : ℝ))
  have hc_ge_one : 1 ≤ c := by
    have hNge : (2 + lam) * (n : ℝ) ≤ (N n : ℝ) := Nat.le_ceil _
    have hlamn : 0 ≤ lam * (n : ℝ) := mul_nonneg hlam_pos.le (by positivity)
    have hexp : 0 ≤ (N n : ℝ) - 2 * (n : ℝ) := by nlinarith
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
    simpa [c] using h
  have hscale : (2 : ℝ) ^ (N n) = c * q := by
    dsimp [c, q]
    rw [← Real.rpow_natCast (2 : ℝ) (N n), ← Real.rpow_natCast (2 : ℝ) (2 * n)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have hψcomp := (hpsi_prop q hqL_use).2 c hc_ge_one
  have hψ_N : T.psi ((2 : ℝ) ^ (N n)) ≤ 2 * c ^ 2 * T.psi q := by
    rwa [← hscale] at hψcomp
  have hmul_nonneg : 0 ≤ (2 : ℝ) ^ ((N n : ℝ) * δ') := Real.rpow_nonneg (by norm_num) _
  have hψ_bound : (2 : ℝ) ^ ((N n : ℝ) * δ') * T.psi ((2 : ℝ) ^ (N n)) ≤
      (2 : ℝ) ^ ((n : ℝ) * δ) * T.psi q := by
    calc
      (2 : ℝ) ^ ((N n : ℝ) * δ') * T.psi ((2 : ℝ) ^ (N n))
          ≤ (2 : ℝ) ^ ((N n : ℝ) * δ') * (2 * c ^ 2 * T.psi q) :=
            mul_le_mul_of_nonneg_left hψ_N hmul_nonneg
      _ = ((2 : ℝ) ^ ((N n : ℝ) * δ') * (2 * c ^ 2)) * T.psi q := by ring
      _ ≤ (2 : ℝ) ^ ((n : ℝ) * δ) * T.psi q :=
            mul_le_mul_of_nonneg_right hcoeff_n hq_nonneg
  have hm_final : (m : ℝ) + 1 ≤ (2 : ℝ) ^ ((n : ℝ) * δ) * T.psi q :=
    hm.trans hψ_bound
  calc
    (Metric.coveringNumber (4 * (2 : ℝ≥0)⁻¹ ^ n)
        (univ : Set (CodedMetricMeasure.Space d)) : ℝ≥0∞)
        ≤ (Metric.coveringNumber (Real.toNNReal Rreal)
            (univ : Set (CodedMetricMeasure.Space d)) : ℝ≥0∞) := by
          exact_mod_cast hmono
    _ ≤ ((m + 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast hcover_num
    _ = ENNReal.ofReal ((m : ℝ) + 1) := by
          rw [← ENNReal.ofReal_natCast]
          push_cast
          rfl
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) * δ) * T.psi q) :=
          ENNReal.ofReal_le_ofReal hm_final
    _ = ENNReal.ofReal ((2 : ℝ) ^ (n * δ) * T.psi ((2 : ℝ) ^ (2 * n))) := rfl

end LevyMaps
