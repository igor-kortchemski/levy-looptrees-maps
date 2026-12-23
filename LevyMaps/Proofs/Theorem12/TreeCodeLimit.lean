module

public import LevyMaps.Proofs.Theorem12.TreeCode
public import LevyMaps.Proofs.Theorem12.GridPath
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Order.Filter.AtTopBot.Archimedean
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Limits of maps coded by labelled trees
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure BGW.RandomMaps
open scoped unitInterval

private lemma treeCodeLimit_dist_I_eq (s t : I) : dist s t = |(s : ℝ) - (t : ℝ)| := by
  rw [Subtype.dist_eq, Real.dist_eq]

private lemma treeCodeLimit_gridMatrix_eq_gridPath (n : ℕ) (x : ℕ → ℕ → ℝ) (s t : I) :
    gridMatrix n x (s, t) = gridPath n (fun i => gridPath n (x i) t) s := by
  change (∑ i ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1),
    gridWeight n i s * gridWeight n l t * x i l) =
    ∑ i ∈ Finset.range (n + 1),
      gridWeight n i s * ∑ l ∈ Finset.range (n + 1), gridWeight n l t * x i l
  simp only [Finset.mul_sum, mul_assoc]

private lemma treeCodeLimit_gridMatrix_div {n : ℕ} (hn : 0 < n) (x : ℕ → ℕ → ℝ) {i l : ℕ}
    (s t : I) (hs : (s : ℝ) = i / n) (ht : (t : ℝ) = l / n) :
    gridMatrix n x (s, t) = x i l := by
  rw [treeCodeLimit_gridMatrix_eq_gridPath, gridPath_div hn _ s hs, gridPath_div hn _ t ht]

private lemma treeCodeLimit_continuousMap_tendsto_apply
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

private noncomputable def treeCodeLimit_gridPt (M i : ℕ) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((i : ℝ) / (M : ℝ))

private lemma treeCodeLimit_gridPt_coe {M i : ℕ} (hM : 0 < M) (hi : i ≤ M) :
    (treeCodeLimit_gridPt M i : ℝ) = (i : ℝ) / (M : ℝ) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hmem : (i : ℝ) / (M : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg i) hMpos.le, ?_⟩
    exact (div_le_one hMpos).mpr (by exact_mod_cast hi)
  rw [treeCodeLimit_gridPt, Set.coe_projIcc, min_eq_right hmem.2, max_eq_right hmem.1]

private lemma treeCodeLimit_tendsto_gridPt {M i : ℕ → ℕ} {s : I}
    (his : Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun j => treeCodeLimit_gridPt (M j) (i j)) atTop (𝓝 s) := by
  have hproj : Tendsto (fun j => Set.projIcc (0 : ℝ) 1 zero_le_one ((i j : ℝ) / (M j : ℝ)))
      atTop (𝓝 (Set.projIcc (0 : ℝ) 1 zero_le_one (s : ℝ))) :=
    ((continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)).tendsto (s : ℝ)).comp his
  have hseq : Set.projIcc (0 : ℝ) 1 zero_le_one (s : ℝ) = s := by
    rw [Set.projIcc_of_mem zero_le_one s.2]
  rw [hseq] at hproj
  simpa [treeCodeLimit_gridPt] using hproj

private lemma treeCodeLimit_tendsto_gridPath_apply
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {x : ℕ → ℕ → ℝ} {Z : C(I, ℝ)}
    (hZ : Tendsto (fun j => gridPath (M j) (x j)) atTop (𝓝 Z))
    {i : ℕ → ℕ} {s : I} (hi : ∀ᶠ j in atTop, i j ≤ M j)
    (his : Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun j => x j (i j)) atTop (𝓝 (Z s)) := by
  have hMpos : ∀ᶠ j in atTop, 0 < M j := hM.eventually_gt_atTop 0
  have hp : Tendsto (fun j => treeCodeLimit_gridPt (M j) (i j)) atTop (𝓝 s) :=
    treeCodeLimit_tendsto_gridPt his
  have hval : Tendsto (fun j => gridPath (M j) (x j) (treeCodeLimit_gridPt (M j) (i j)))
      atTop (𝓝 (Z s)) :=
    treeCodeLimit_continuousMap_tendsto_apply hZ hp
  have hcongr : (fun j => gridPath (M j) (x j) (treeCodeLimit_gridPt (M j) (i j)))
      =ᶠ[atTop] (fun j => x j (i j)) := by
    filter_upwards [hMpos, hi] with j hMj hij
    exact gridPath_div hMj (x j) (treeCodeLimit_gridPt (M j) (i j))
      (treeCodeLimit_gridPt_coe hMj hij)
  exact hval.congr' hcongr

private lemma treeCodeLimit_tendsto_gridMatrix_apply
    {M : ℕ → ℕ} (hM : Tendsto M atTop atTop) {x : ℕ → ℕ → ℕ → ℝ} {C : C(I × I, ℝ)}
    (hC : Tendsto (fun j => gridMatrix (M j) (x j)) atTop (𝓝 C))
    {i l : ℕ → ℕ} {s u : I} (hi : ∀ᶠ j in atTop, i j ≤ M j) (hl : ∀ᶠ j in atTop, l j ≤ M j)
    (his : Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ)))
    (hlu : Tendsto (fun j => (l j : ℝ) / (M j : ℝ)) atTop (𝓝 (u : ℝ))) :
    Tendsto (fun j => x j (i j) (l j)) atTop (𝓝 (C (s, u))) := by
  have hMpos : ∀ᶠ j in atTop, 0 < M j := hM.eventually_gt_atTop 0
  have hp : Tendsto (fun j => treeCodeLimit_gridPt (M j) (i j)) atTop (𝓝 s) :=
    treeCodeLimit_tendsto_gridPt his
  have hq : Tendsto (fun j => treeCodeLimit_gridPt (M j) (l j)) atTop (𝓝 u) :=
    treeCodeLimit_tendsto_gridPt hlu
  have hpair : Tendsto (fun j => (treeCodeLimit_gridPt (M j) (i j),
      treeCodeLimit_gridPt (M j) (l j))) atTop (𝓝 (s, u)) := hp.prodMk_nhds hq
  have hval : Tendsto (fun j => gridMatrix (M j) (x j)
      (treeCodeLimit_gridPt (M j) (i j), treeCodeLimit_gridPt (M j) (l j)))
      atTop (𝓝 (C (s, u))) :=
    treeCodeLimit_continuousMap_tendsto_apply hC hpair
  have hcongr : (fun j => gridMatrix (M j) (x j)
      (treeCodeLimit_gridPt (M j) (i j), treeCodeLimit_gridPt (M j) (l j)))
      =ᶠ[atTop] (fun j => x j (i j) (l j)) := by
    filter_upwards [hMpos, hi, hl] with j hMj hij hlj
    exact treeCodeLimit_gridMatrix_div hMj (x j)
      (treeCodeLimit_gridPt (M j) (i j)) (treeCodeLimit_gridPt (M j) (l j))
      (treeCodeLimit_gridPt_coe hMj hij) (treeCodeLimit_gridPt_coe hMj hlj)
  exact hval.congr' hcongr

private lemma treeCodeLimit_floor_mul_le {M : ℕ → ℕ} (s : I) (j : ℕ) :
    ⌊(M j : ℝ) * (s : ℝ)⌋₊ ≤ M j := by
  have h0 : 0 ≤ (M j : ℝ) * (s : ℝ) := mul_nonneg (Nat.cast_nonneg _) s.2.1
  have h1 : (⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ (M j : ℝ) * (s : ℝ) := Nat.floor_le h0
  have h2 : (M j : ℝ) * (s : ℝ) ≤ (M j : ℝ) := by
    calc (M j : ℝ) * (s : ℝ) ≤ (M j : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left s.2.2 (Nat.cast_nonneg _)
      _ = (M j : ℝ) := mul_one _
  have h3 : (⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℝ) ≤ (M j : ℝ) := le_trans h1 h2
  exact_mod_cast h3

private lemma treeCodeLimit_floor_mul_mono {M : ℕ → ℕ} {s u : I} (hsu : s ≤ u) (j : ℕ) :
    ⌊(M j : ℝ) * (s : ℝ)⌋₊ ≤ ⌊(M j : ℝ) * (u : ℝ)⌋₊ := by
  have hsuR : (s : ℝ) ≤ (u : ℝ) := hsu
  exact Nat.floor_mono (mul_le_mul_of_nonneg_left hsuR (Nat.cast_nonneg _))

private lemma treeCodeLimit_tendsto_floor_div {M : ℕ → ℕ} (hM : Tendsto M atTop atTop)
    (s : I) :
    Tendsto (fun j => ((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) / (M j : ℝ)) atTop
      (𝓝 (s : ℝ)) := by
  have hMpos : ∀ᶠ j in atTop, 0 < M j := hM.eventually_gt_atTop 0
  have hMcast : Tendsto (fun j => (M j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hinv : Tendsto (fun j => ((M j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hMcast
  have herr : ∀ᶠ j in atTop,
      dist (((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) / (M j : ℝ)) (s : ℝ) ≤ ((M j : ℝ))⁻¹ := by
    filter_upwards [hMpos] with j hMj
    have hMjR : (0 : ℝ) < (M j : ℝ) := by exact_mod_cast hMj
    have hx0 : 0 ≤ (M j : ℝ) * (s : ℝ) := mul_nonneg hMjR.le s.2.1
    have hfl1 : ((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) ≤ (M j : ℝ) * (s : ℝ) := Nat.floor_le hx0
    have hfl2 : (M j : ℝ) * (s : ℝ) - 1 < ((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((M j : ℝ) * (s : ℝ))
      linarith
    have hnum : |((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) - (M j : ℝ) * (s : ℝ)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [Real.dist_eq]
    have hsub : ((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) / (M j : ℝ) - (s : ℝ) =
        (((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) - (M j : ℝ) * (s : ℝ)) / (M j : ℝ) := by
      rw [sub_div]
      congr 1
      rw [mul_comm, mul_div_cancel_right₀ _ hMjR.ne']
    rw [hsub, abs_div, abs_of_pos hMjR]
    calc |((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) - (M j : ℝ) * (s : ℝ)| / (M j : ℝ)
        ≤ 1 / (M j : ℝ) := div_le_div_of_nonneg_right hnum hMjR.le
      _ = ((M j : ℝ))⁻¹ := one_div _
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) herr hinv)

private lemma treeCodeLimit_tendsto_floor_mul_inv {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (c : ℝ) :
    Tendsto (fun j => ((⌊c * R j⌋ : ℤ) : ℝ) / R j) atTop (𝓝 c) := by
  have hRpos : ∀ᶠ j in atTop, 0 < R j := hR.eventually_gt_atTop 0
  have hinv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hR
  have herr : ∀ᶠ j in atTop,
      dist (((⌊c * R j⌋ : ℤ) : ℝ) / R j) c ≤ (R j)⁻¹ := by
    filter_upwards [hRpos] with j hRj
    rw [Real.dist_eq]
    have hsub : ((⌊c * R j⌋ : ℤ) : ℝ) / R j - c =
        (((⌊c * R j⌋ : ℤ) : ℝ) - c * R j) / R j := by
      rw [sub_div, mul_div_cancel_right₀ c hRj.ne']
    rw [hsub, abs_div, abs_of_pos hRj]
    have hnum : |((⌊c * R j⌋ : ℤ) : ℝ) - c * R j| ≤ 1 := by
      rw [abs_le]
      constructor
      · have := Int.sub_one_lt_floor (c * R j)
        linarith
      · have := Int.floor_le (c * R j)
        linarith
    calc |((⌊c * R j⌋ : ℤ) : ℝ) - c * R j| / R j
        ≤ 1 / R j := div_le_div_of_nonneg_right hnum hRj.le
      _ = (R j)⁻¹ := one_div _
  exact tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) herr hinv)

/-- Suppose that the rescaled paths, labels and distances of labelled trees converge, to a regular excursion, a
function `z` and a function `c` on the square, and that the leaves become numerous and equidistributed. Then `c`
is a pseudo-distance bounded by `z s + z u - 2 min z` over `[s,u]`, it satisfies the separation property, and the maps
converge to the space coded by `c`. -/
theorem TreeCode.limit {f : D 1 ℝ} {z : C(I, ℝ)} {c : C(I × I, ℝ)} (hf : RegularExcursion f) {M : ℕ → ℕ}
    {r : ℕ → ℝ} (hM : Tendsto M atTop atTop) (hr : Tendsto r atTop atTop) {t : ℕ → TreeCode}
    {d : ℕ → ℕ → ℕ → ℕ} (hsize : ∀ j, (t j).size = M j) (hd : ∀ j, (t j).IsCornerDist (d j))
    (hpath : Tendsto (fun j => wordPath (M j) (r j) (t j).word) atTop (𝓝 f))
    (hz : Tendsto (fun j => gridPath (M j) fun i => ((t j).label i : ℝ) / √(2 * r j)) atTop (𝓝 z))
    (hc : Tendsto (fun j => gridMatrix (M j) fun i l => (d j i l : ℝ) / √(2 * r j)) atTop (𝓝 c))
    (hclock : ∀ ε > 0, ∀ᶠ j in atTop, ∀ b ≤ M j,
      |(zeroCount (t j).word b : ℝ) / zeroCount (t j).word (M j) - b / M j| ≤ ε)
    (hzero : Tendsto (fun j => zeroCount (t j).word (M j)) atTop atTop) :
    c ∈ pseudometricCodes ∧
      (∀ s u : I, s ≤ u → ∀ m : ℝ, (∀ v ∈ Icc s u, m ≤ z v) → c (s, u) ≤ z s + z u - 2 * m) ∧
      Separates f z (fun s u => c (s, u)) ∧
      Tendsto (fun j => (t j).space (r j)) atTop (𝓝 (codeSpace c)) := by
  classical
  let R : ℕ → ℝ := fun j => √(2 * r j)
  have h2r : Tendsto (fun j => 2 * r j) atTop atTop :=
    hr.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hR : Tendsto R atTop atTop := Real.tendsto_sqrt_atTop.comp h2r
  have hRpos : ∀ᶠ j in atTop, 0 < R j := hR.eventually_gt_atTop 0
  have hRinv : Tendsto (fun j => (R j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hR
  have hrpos : ∀ᶠ j in atTop, 0 < r j := by
    filter_upwards [hRpos] with j hj
    have h2 : 0 < 2 * r j := Real.sqrt_pos.mp hj
    linarith
  have hMpos : ∀ᶠ j in atTop, 0 < M j := hM.eventually_gt_atTop 0
  have hMcast : Tendsto (fun j => (M j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hMinv : Tendsto (fun j => ((M j : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hMcast

  have hzseq : ∀ (i : ℕ → ℕ) (s : I), (∀ᶠ j in atTop, i j ≤ M j) →
      Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ)) →
      Tendsto (fun j => ((t j).label (i j) : ℝ) / √(2 * r j)) atTop (𝓝 (z s)) := by
    intro i s hi his
    simpa using treeCodeLimit_tendsto_gridPath_apply hM hz hi his
  have hDseq : ∀ (i l : ℕ → ℕ) (s u : I), (∀ᶠ j in atTop, i j ≤ M j) →
      (∀ᶠ j in atTop, l j ≤ M j) →
      Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ)) →
      Tendsto (fun j => (l j : ℝ) / (M j : ℝ)) atTop (𝓝 (u : ℝ)) →
      Tendsto (fun j => (d j (i j) (l j) : ℝ) / √(2 * r j)) atTop (𝓝 (c (s, u))) := by
    intro i l s u hi hl his hlu
    simpa using treeCodeLimit_tendsto_gridMatrix_apply hM hc hi hl his hlu

  have hcodes : c ∈ pseudometricCodes := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      let i : ℕ → ℕ := fun j => ⌊(M j : ℝ) * (s : ℝ)⌋₊
      have hle : ∀ᶠ j in atTop, i j ≤ M j :=
        Eventually.of_forall fun j => treeCodeLimit_floor_mul_le s j
      have hlim : Tendsto (fun j => (i j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ)) :=
        treeCodeLimit_tendsto_floor_div hM s
      have hDlim := hDseq i i s s hle hle hlim hlim
      have hzero : (fun j => (d j (i j) (i j) : ℝ) / √(2 * r j)) =ᶠ[atTop] fun _ => (0 : ℝ) := by
        filter_upwards with j
        rw [(hd j).self (i j)]
        simp
      have h0lim : Tendsto (fun j => (d j (i j) (i j) : ℝ) / √(2 * r j)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.congr' hzero.symm
      exact tendsto_nhds_unique hDlim h0lim
    · intro s u
      let is : ℕ → ℕ := fun j => ⌊(M j : ℝ) * (s : ℝ)⌋₊
      let iu : ℕ → ℕ := fun j => ⌊(M j : ℝ) * (u : ℝ)⌋₊
      have hles : ∀ᶠ j in atTop, is j ≤ M j :=
        Eventually.of_forall fun j => treeCodeLimit_floor_mul_le s j
      have hleu : ∀ᶠ j in atTop, iu j ≤ M j :=
        Eventually.of_forall fun j => treeCodeLimit_floor_mul_le u j
      have hlims := treeCodeLimit_tendsto_floor_div hM s
      have hlimu := treeCodeLimit_tendsto_floor_div hM u
      have h1 := hDseq is iu s u hles hleu hlims hlimu
      have h2 := hDseq iu is u s hleu hles hlimu hlims
      have heq : (fun j => (d j (is j) (iu j) : ℝ) / √(2 * r j)) =
          (fun j => (d j (iu j) (is j) : ℝ) / √(2 * r j)) := by
        funext j
        rw [(hd j).comm (is j) (iu j)]
      exact tendsto_nhds_unique h1 (heq ▸ h2)
    · intro s t u
      let is : ℕ → ℕ := fun j => ⌊(M j : ℝ) * (s : ℝ)⌋₊
      let it : ℕ → ℕ := fun j => ⌊(M j : ℝ) * (t : ℝ)⌋₊
      let iu : ℕ → ℕ := fun j => ⌊(M j : ℝ) * (u : ℝ)⌋₊
      have hles : ∀ᶠ j in atTop, is j ≤ M j :=
        Eventually.of_forall fun j => treeCodeLimit_floor_mul_le s j
      have hlet : ∀ᶠ j in atTop, it j ≤ M j :=
        Eventually.of_forall fun j => treeCodeLimit_floor_mul_le t j
      have hleu : ∀ᶠ j in atTop, iu j ≤ M j :=
        Eventually.of_forall fun j => treeCodeLimit_floor_mul_le u j
      have hlims := treeCodeLimit_tendsto_floor_div hM s
      have hlimt := treeCodeLimit_tendsto_floor_div hM t
      have hlimu := treeCodeLimit_tendsto_floor_div hM u
      have hst := hDseq is it s t hles hlet hlims hlimt
      have htu := hDseq it iu t u hlet hleu hlimt hlimu
      have hsu := hDseq is iu s u hles hleu hlims hlimu
      have hle_ev : ∀ᶠ j in atTop, (d j (is j) (iu j) : ℝ) / √(2 * r j) ≤
          (d j (is j) (it j) : ℝ) / √(2 * r j) + (d j (it j) (iu j) : ℝ) / √(2 * r j) := by
        filter_upwards [hRpos] with j hRj
        have hRj' : (0 : ℝ) < √(2 * r j) := by simpa [R] using hRj
        have htri : d j (is j) (iu j) ≤ d j (is j) (it j) + d j (it j) (iu j) :=
          (hd j).triangle (is j) (it j) (iu j)
        have hcast : (d j (is j) (iu j) : ℝ) ≤
            (d j (is j) (it j) : ℝ) + (d j (it j) (iu j) : ℝ) := by
          exact_mod_cast htri
        rw [← add_div]
        exact div_le_div_of_nonneg_right hcast hRj'.le
      exact le_of_tendsto_of_tendsto hsu (hst.add htu) hle_ev

  have hbound : ∀ s u : I, s ≤ u → ∀ m : ℝ, (∀ v ∈ Icc s u, m ≤ z v) →
      c (s, u) ≤ z s + z u - 2 * m := by
    intro s u hsu m hm
    have hcalc : ∀ ε > 0, c (s, u) ≤ z s + z u - 2 * m + 2 * ε := by
      intro ε hε
      obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous z.continuous) (ε / 2) (by positivity)
      let is : ℕ → ℕ := fun j => ⌊(M j : ℝ) * (s : ℝ)⌋₊
      let iu : ℕ → ℕ := fun j => ⌊(M j : ℝ) * (u : ℝ)⌋₊
      have his_le : ∀ j, is j ≤ M j := fun j => treeCodeLimit_floor_mul_le s j
      have hiu_le : ∀ j, iu j ≤ M j := fun j => treeCodeLimit_floor_mul_le u j
      have his_lim : Tendsto (fun j => (is j : ℝ) / (M j : ℝ)) atTop (𝓝 (s : ℝ)) :=
        treeCodeLimit_tendsto_floor_div hM s
      have hiu_lim : Tendsto (fun j => (iu j : ℝ) / (M j : ℝ)) atTop (𝓝 (u : ℝ)) :=
        treeCodeLimit_tendsto_floor_div hM u
      have hisu : ∀ j, is j ≤ iu j := fun j => treeCodeLimit_floor_mul_mono hsu j
      let mj : ℕ → ℤ := fun j => ⌊(m - ε) * R j⌋
      have hdist_err : ∀ᶠ j in atTop,
          dist (gridPath (M j) (fun i => ((t j).label i : ℝ) / √(2 * r j))) z < ε / 2 := by
        have h := (tendsto_iff_dist_tendsto_zero.mp hz).eventually
          (eventually_lt_nhds (by positivity : (0 : ℝ) < ε / 2))
        simpa using h
      have hMinv_small : ∀ᶠ j in atTop, ((M j : ℝ))⁻¹ < δ :=
        hMinv.eventually (eventually_lt_nhds hδpos)
      have hgood : ∀ᶠ j in atTop, 0 < M j ∧ 0 < R j ∧ ((M j : ℝ))⁻¹ < δ ∧
          dist (gridPath (M j) (fun i => ((t j).label i : ℝ) / √(2 * r j))) z < ε / 2 := by
        filter_upwards [hMpos, hRpos, hMinv_small, hdist_err] with j h1 h2 h3 h4
        exact ⟨h1, h2, h3, h4⟩
      have hle_ev : ∀ᶠ j in atTop,
          (d j (is j) (iu j) : ℝ) / √(2 * r j) ≤
            ((t j).label (is j) : ℝ) / √(2 * r j) +
              ((t j).label (iu j) : ℝ) / √(2 * r j) -
              2 * ((mj j : ℝ) / √(2 * r j)) + 2 / √(2 * r j) := by
        filter_upwards [hgood] with j hgoodj
        obtain ⟨hMj, hRj, _, hZdist⟩ := hgoodj
        have hMjR : (0 : ℝ) < (M j : ℝ) := by exact_mod_cast hMj
        have hRj' : (0 : ℝ) < √(2 * r j) := by simpa [R] using hRj
        have hlabels : ∀ k, is j ≤ k → k ≤ iu j → mj j ≤ (t j).label k := by
          intro k hik hku
          have hkM : k ≤ M j := le_trans hku (hiu_le j)
          let tk : I := treeCodeLimit_gridPt (M j) k
          have htk : (tk : ℝ) = (k : ℝ) / (M j : ℝ) := treeCodeLimit_gridPt_coe hMj hkM
          have hz_tk : m - ε / 2 ≤ z tk := by
            by_cases hks : (s : ℝ) ≤ (k : ℝ) / (M j : ℝ)
            · have hkuR : (k : ℝ) / (M j : ℝ) ≤ (u : ℝ) := by
                have h1 : (k : ℝ) ≤ (iu j : ℝ) := by exact_mod_cast hku
                have h2 : (iu j : ℝ) ≤ (M j : ℝ) * (u : ℝ) :=
                  Nat.floor_le (mul_nonneg hMjR.le u.2.1)
                have h3 : (M j : ℝ) * (u : ℝ) / (M j : ℝ) = (u : ℝ) := by
                  rw [mul_div_cancel_left₀ _ hMjR.ne']
                have h4 : (k : ℝ) / (M j : ℝ) ≤ (M j : ℝ) * (u : ℝ) / (M j : ℝ) :=
                  div_le_div_of_nonneg_right (le_trans h1 h2) hMjR.le
                rwa [h3] at h4
              have htk_mem : tk ∈ Icc s u := by
                refine ⟨?_, ?_⟩
                · rw [← Subtype.coe_le_coe]
                  simpa [htk] using hks
                · rw [← Subtype.coe_le_coe]
                  simpa [htk] using hkuR
              have hmem := hm tk htk_mem
              linarith
            · have hlt : (k : ℝ) / (M j : ℝ) < (s : ℝ) := lt_of_not_ge hks
              have hikR : (is j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
              have hfl_gt : (M j : ℝ) * (s : ℝ) - 1 < (is j : ℝ) := by
                have hfl := Nat.lt_floor_add_one ((M j : ℝ) * (s : ℝ))
                have hcast : (is j : ℝ) = ((⌊(M j : ℝ) * (s : ℝ)⌋₊ : ℕ) : ℝ) := rfl
                linarith
              have hnum : (M j : ℝ) * (s : ℝ) - (k : ℝ) < 1 := by linarith
              have hgap : (s : ℝ) - (k : ℝ) / (M j : ℝ) < ((M j : ℝ))⁻¹ := by
                have heq : (s : ℝ) - (k : ℝ) / (M j : ℝ) =
                    ((M j : ℝ) * (s : ℝ) - (k : ℝ)) / (M j : ℝ) := by
                  field_simp [hMjR.ne']
                rw [heq, div_lt_iff₀ hMjR]
                rw [inv_mul_cancel₀ hMjR.ne']
                exact hnum
              have hdist_tks : dist tk s < δ := by
                rw [treeCodeLimit_dist_I_eq, htk]
                have hnonpos : (k : ℝ) / (M j : ℝ) - (s : ℝ) ≤ 0 := by linarith
                rw [abs_of_nonpos hnonpos]
                linarith
              have hz_close : dist (z tk) (z s) < ε / 2 := hδ hdist_tks
              rw [Real.dist_eq] at hz_close
              have hzs : m ≤ z s := hm s (Set.mem_Icc.mpr ⟨le_rfl, hsu⟩)
              have := (abs_lt.mp hz_close).1
              linarith
          have hZ_tk_dist : dist (gridPath (M j)
              (fun i => ((t j).label i : ℝ) / √(2 * r j)) tk) (z tk) < ε / 2 :=
            lt_of_le_of_lt
              (ContinuousMap.dist_apply_le_dist
                (f := gridPath (M j) (fun i => ((t j).label i : ℝ) / √(2 * r j))) (g := z) tk)
              hZdist
          have hZ_eq : gridPath (M j) (fun i => ((t j).label i : ℝ) / √(2 * r j)) tk =
              ((t j).label k : ℝ) / √(2 * r j) :=
            gridPath_div hMj (fun i => ((t j).label i : ℝ) / √(2 * r j)) tk htk
          rw [hZ_eq, Real.dist_eq] at hZ_tk_dist
          have hzjk : m - ε ≤ ((t j).label k : ℝ) / √(2 * r j) := by
            have := (abs_lt.mp hZ_tk_dist).1
            linarith
          have hgt : (m - ε) * R j ≤ ((t j).label k : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right hzjk hRj'.le
            rw [div_mul_cancel₀ _ hRj'.ne'] at hmul
            simpa [R] using hmul
          have hfl : ((mj j : ℤ) : ℝ) ≤ ((t j).label k : ℝ) := by
            have hfloor : ((mj j : ℤ) : ℝ) ≤ (m - ε) * R j := by
              simpa [mj] using Int.floor_le ((m - ε) * R j)
            exact le_trans hfloor hgt
          exact_mod_cast hfl
        have hle_label := (hd j).le_label (is j) (iu j) (hisu j)
          (by rw [hsize j]; exact hiu_le j) (mj j) hlabels
        have hcast : (d j (is j) (iu j) : ℝ) ≤
            ((t j).label (is j) : ℝ) + ((t j).label (iu j) : ℝ) - 2 * (mj j : ℝ) + 2 := by
          exact_mod_cast hle_label
        have hdiv := div_le_div_of_nonneg_right hcast hRj'.le
        have hrw : (((t j).label (is j) : ℝ) + ((t j).label (iu j) : ℝ) - 2 * (mj j : ℝ) + 2) /
            √(2 * r j) =
            ((t j).label (is j) : ℝ) / √(2 * r j) +
              ((t j).label (iu j) : ℝ) / √(2 * r j) -
              2 * ((mj j : ℝ) / √(2 * r j)) + 2 / √(2 * r j) := by
          field_simp [hRj'.ne']
        rw [hrw] at hdiv
        exact hdiv
      have hDlim : Tendsto (fun j => (d j (is j) (iu j) : ℝ) / √(2 * r j)) atTop
          (𝓝 (c (s, u))) :=
        hDseq is iu s u (Eventually.of_forall his_le) (Eventually.of_forall hiu_le) his_lim hiu_lim
      have hzs_lim : Tendsto (fun j => ((t j).label (is j) : ℝ) / √(2 * r j)) atTop
          (𝓝 (z s)) :=
        hzseq is s (Eventually.of_forall his_le) his_lim
      have hzu_lim : Tendsto (fun j => ((t j).label (iu j) : ℝ) / √(2 * r j)) atTop
          (𝓝 (z u)) :=
        hzseq iu u (Eventually.of_forall hiu_le) hiu_lim
      have hmj_lim : Tendsto (fun j => (mj j : ℝ) / √(2 * r j)) atTop (𝓝 (m - ε)) := by
        have h := treeCodeLimit_tendsto_floor_mul_inv hR (m - ε)
        simpa [mj, R] using h
      have h2lim : Tendsto (fun j => 2 / √(2 * r j)) atTop (𝓝 0) := by
        have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hRinv
        simpa [R, div_eq_mul_inv] using h
      have htwolim : Tendsto (fun j => 2 * ((mj j : ℝ) / √(2 * r j))) atTop
          (𝓝 (2 * (m - ε))) := by
        have h := (tendsto_const_nhds (x := (2 : ℝ))).mul hmj_lim
        simpa using h
      have hRHSlim : Tendsto (fun j =>
          ((t j).label (is j) : ℝ) / √(2 * r j) +
            ((t j).label (iu j) : ℝ) / √(2 * r j) -
            2 * ((mj j : ℝ) / √(2 * r j)) + 2 / √(2 * r j)) atTop
          (𝓝 (z s + z u - 2 * (m - ε))) := by
        have h := ((hzs_lim.add hzu_lim).sub htwolim).add h2lim
        simpa using h
      have hle_final : c (s, u) ≤ z s + z u - 2 * (m - ε) :=
        le_of_tendsto_of_tendsto hDlim hRHSlim hle_ev
      linarith
    by_contra hcon
    have hgt : z s + z u - 2 * m < c (s, u) := lt_of_not_ge hcon
    have hpos : 0 < (c (s, u) - (z s + z u - 2 * m)) / 4 := by linarith
    have h := hcalc _ hpos
    linarith

  have hsep : Separates f z (fun s u => c (s, u)) := by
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

  have hconv : Tendsto (fun j => (t j).space (r j)) atTop (𝓝 (codeSpace c)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    set ε' : ℝ := ε / 31 with hε'
    have hε'pos : 0 < ε' := by positivity
    obtain ⟨δc, hδcpos, hδc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous c.continuous) (ε' / 2) (by positivity)
    set κ : ℝ := δc / 8 with hκ
    have hκpos : 0 < κ := by positivity
    have h4κ : 4 * κ = δc / 2 := by rw [hκ]; ring
    have hclose4 : ∀ s u : I, |(s : ℝ) - (u : ℝ)| ≤ 4 * κ → c (s, u) ≤ ε' := by
      intro s u hsu
      have hdist : dist (s, u) (s, s) < δc := by
        rw [dist_prod_same_left, treeCodeLimit_dist_I_eq, abs_sub_comm]
        linarith
      have hc_ss : c (s, s) = 0 := hcodes.1 s
      have h := hδc hdist
      rw [hc_ss, Real.dist_eq, sub_zero] at h
      have h2 := (abs_lt.mp h).2
      linarith
    have hclock_ev : ∀ᶠ j in atTop, ∀ b ≤ M j,
        |(zeroCount (t j).word b : ℝ) / zeroCount (t j).word (M j) - b / M j| ≤ κ :=
      hclock κ hκpos
    have hMinvκ : ∀ᶠ j in atTop, ((M j : ℝ))⁻¹ < κ :=
      hMinv.eventually (eventually_lt_nhds hκpos)
    have hCdist_ev : ∀ᶠ j in atTop,
        dist (gridMatrix (M j) (fun i l => (d j i l : ℝ) / √(2 * r j))) c < ε' := by
      have h := (tendsto_iff_dist_tendsto_zero.mp hc).eventually
        (eventually_lt_nhds hε'pos)
      simpa using h
    have hRinv_ev : ∀ᶠ j in atTop, (R j)⁻¹ ≤ ε' :=
      hRinv.eventually (eventually_le_nhds hε'pos)
    have hZinv_ev : ∀ᶠ j in atTop, (zeroCount (t j).word (M j) : ℝ)⁻¹ ≤ ε' := by
      have hZ : Tendsto (fun j => (zeroCount (t j).word (M j) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hzero
      have hZinv : Tendsto (fun j => (zeroCount (t j).word (M j) : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hZ
      exact hZinv.eventually (eventually_le_nhds hε'pos)
    have hev : ∀ᶠ j in atTop, dist ((t j).space (r j)) (codeSpace c) < ε := by
      filter_upwards [hrpos, hMpos, hclock_ev, hMinvκ, hCdist_ev, hRinv_ev, hZinv_ev]
        with j hrj hMj hclk hMinvj hCdistj hRinvj hZinvj
      have hdist_le := (hd j).dist_codeSpace_le (r j) hrj ε' κ hκpos
        (by
          intro b hb
          have hbM : b ≤ M j := by rwa [hsize j] at hb
          have h := hclk b hbM
          simpa [hsize j] using h)
        c hcodes
        (by
          intro s u hsu
          apply hclose4
          have h2M : 2 / (M j : ℝ) ≤ 2 * κ := by
            rw [div_eq_mul_inv]
            nlinarith [hMinvj]
          calc |(s : ℝ) - (u : ℝ)| ≤ 2 * κ + 2 / (t j).size := hsu
            _ = 2 * κ + 2 / (M j : ℝ) := by rw [hsize j]
            _ ≤ 2 * κ + 2 * κ := by linarith
            _ = 4 * κ := by ring)
        (by
          intro i hi l hl s u hs hu
          have hgrid : gridMatrix (M j) (fun i l => (d j i l : ℝ) / √(2 * r j)) (s, u) =
              (d j i l : ℝ) / √(2 * r j) := by
            refine treeCodeLimit_gridMatrix_div hMj
              (fun i l => (d j i l : ℝ) / √(2 * r j)) s u ?_ ?_
            · rw [hs, hsize j]
            · rw [hu, hsize j]
          have hdapp := ContinuousMap.dist_apply_le_dist
            (f := gridMatrix (M j) (fun i l => (d j i l : ℝ) / √(2 * r j))) (g := c) (s, u)
          rw [hgrid, Real.dist_eq] at hdapp
          exact hdapp.trans (le_of_lt hCdistj))
      have h1 : (√(2 * r j))⁻¹ ≤ ε' := by simpa [R] using hRinvj
      have h2 : 1 / (zeroCount (t j).word (t j).size : ℝ) ≤ ε' := by
        rw [hsize j, one_div]
        exact hZinvj
      have h10 : 10 * (ε' + (√(2 * r j))⁻¹ + 1 / (zeroCount (t j).word (t j).size : ℝ)) ≤
          10 * (ε' + ε' + ε') := by
        gcongr
      have hfin : 10 * (ε' + ε' + ε') < ε := by
        rw [hε']
        nlinarith [hε]
      exact lt_of_le_of_lt hdist_le (lt_of_le_of_lt h10 hfin)
    exact Filter.eventually_atTop.mp hev

  exact ⟨hcodes, hbound, hsep, hconv⟩

end LevyMaps
