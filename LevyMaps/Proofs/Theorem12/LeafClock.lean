module

public import LevyMaps.Proofs.Theorem12.PairCodes
public import LevyMaps.Proofs.Theorem12.WordCutoff
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Nat.ModEq

/-!
# The leaves are asymptotically uniform among the positions of a random word
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval

/-- The number of zeros of a word before the position `b`. -/
def zeroCount (k : ℕ → ℕ) (b : ℕ) : ℕ := ((Finset.range b).filter fun i => k i = 0).card


private def rowZeroCount {n : ℕ} (x : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun i => x i = 0).card

private lemma rowZeroCount_le (n : ℕ) (x : Fin n → ℕ) : rowZeroCount x ≤ n := by
  classical
  calc
    rowZeroCount x ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

private lemma zeroCount_arrangedWord_eq (n : ℕ) (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) :
    zeroCount (arrangedWord x p) n = rowZeroCount x := by
  classical
  unfold zeroCount rowZeroCount
  refine Finset.card_bij (fun i hi => p ⟨i, ?_⟩) ?_ ?_ ?_
  · exact Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  · intro i hi
    have hin : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hk : arrangedWord x p i = 0 := (Finset.mem_filter.mp hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [arrangedWord, hin] using hk
  · intro i₁ hi₁ i₂ hi₂ h
    have hin₁ : i₁ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
    have hin₂ : i₂ < n := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
    have h' := congrArg Fin.val (p.injective h)
    exact h'
  · intro j hj
    have hx : x j = 0 := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj
    let a : Fin n := p.symm j
    have hin : a.val < n := a.isLt
    refine ⟨a.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨hin, ?_⟩
      have har : arrangedWord x p a.val = x (p ⟨a.val, hin⟩) := by
        simp [arrangedWord, hin]
      have hpa : p ⟨a.val, hin⟩ = j := by
        have hfin : (⟨a.val, hin⟩ : Fin n) = a := Fin.ext rfl
        rw [hfin]
        exact p.apply_symm_apply j
      rw [har, hpa]
      exact hx
    · change p ⟨a.val, hin⟩ = j
      have hfin : (⟨a.val, hin⟩ : Fin n) = a := Fin.ext rfl
      rw [hfin]
      exact p.apply_symm_apply j

private lemma abs_wordWalk_le_rowZeroCount {n : ℕ} (x : Fin n → ℕ)
    (p : Equiv.Perm (Fin n)) (hsum : ∑ i, x i + 1 = n) {m : ℕ} (hm : m ≤ n) :
    |((wordWalk (arrangedWord x p) m : ℤ) : ℝ)| ≤ (rowZeroCount x : ℝ) := by
  classical
  let k : ℕ → ℕ := arrangedWord x p
  let Z : ℕ := rowZeroCount x
  let f : ℕ → ℝ := fun i => max ((k i : ℝ) - 1) 0
  have hkval : (∑ i ∈ Finset.range n, (k i : ℝ)) = (n : ℝ) - 1 := by
    have hk_fin : (∑ i : Fin n, (k i : ℝ)) = ∑ i : Fin n, (x (p i) : ℝ) := by
      apply Finset.sum_congr rfl
      intro i _
      simp [k, arrangedWord, i.isLt]
    rw [← Fin.sum_univ_eq_sum_range (fun i => (k i : ℝ)) n, hk_fin]
    rw [Equiv.sum_comp p (fun i : Fin n => (x i : ℝ))]
    have hsumR : (∑ i : Fin n, (x i : ℝ)) + 1 = (n : ℝ) := by
      exact_mod_cast hsum
    linarith
  have hsum_step : (∑ i ∈ Finset.range n, ((k i : ℝ) - 1)) = -1 := by
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    linarith
  have hsum_f : (∑ i ∈ Finset.range n, f i) = (Z : ℝ) - 1 := by
    have hf_eq : ∀ i, f i = ((k i : ℝ) - 1) + (if k i = 0 then (1 : ℝ) else 0) := by
      intro i
      by_cases h : k i = 0
      · simp [f, h]
      · have hki : 1 ≤ k i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h)
        have hpos : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hki
        change max ((k i : ℝ) - 1) 0 =
          ((k i : ℝ) - 1) + (if k i = 0 then (1 : ℝ) else 0)
        have hif : (if k i = 0 then (1 : ℝ) else 0) = 0 := by simp [h]
        rw [max_eq_left (by linarith), hif, add_zero]
    calc
      (∑ i ∈ Finset.range n, f i)
          = ∑ i ∈ Finset.range n,
              (((k i : ℝ) - 1) + (if k i = 0 then (1 : ℝ) else 0)) :=
            Finset.sum_congr rfl (fun i _ => hf_eq i)
      _ = (∑ i ∈ Finset.range n, ((k i : ℝ) - 1)) +
            ∑ i ∈ Finset.range n, (if k i = 0 then (1 : ℝ) else 0) :=
            Finset.sum_add_distrib
      _ = -1 + (Z : ℝ) := by
            rw [hsum_step]
            have hZ : (∑ i ∈ Finset.range n, (if k i = 0 then (1 : ℝ) else 0)) = (Z : ℝ) := by
              rw [Finset.sum_boole]
              exact_mod_cast (zeroCount_arrangedWord_eq n x p)
            rw [hZ]
      _ = (Z : ℝ) - 1 := by ring
  have hwalk : ((wordWalk k m : ℤ) : ℝ) = ∑ i ∈ Finset.range m, ((k i : ℝ) - 1) := by
    rw [wordWalk]
    push_cast
    rfl
  rw [hwalk]
  have hupper : (∑ i ∈ Finset.range m, ((k i : ℝ) - 1)) ≤ (Z : ℝ) := by
    calc
      (∑ i ∈ Finset.range m, ((k i : ℝ) - 1))
          ≤ ∑ i ∈ Finset.range m, f i := by
            apply Finset.sum_le_sum
            intro i _
            exact le_max_left _ _
      _ ≤ ∑ i ∈ Finset.range n, f i := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_subset_range.mpr hm
            · intro i _ _
              exact le_max_right _ _
      _ = (Z : ℝ) - 1 := hsum_f
      _ ≤ (Z : ℝ) := by linarith
  have hlower : -(Z : ℝ) ≤ ∑ i ∈ Finset.range m, ((k i : ℝ) - 1) := by
    have hterm : ∀ i ∈ Finset.range m,
        -((if k i = 0 then (1 : ℝ) else 0)) ≤ ((k i : ℝ) - 1) := by
      intro i _
      by_cases h : k i = 0
      · simp [h]
      · have hki : 1 ≤ k i := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h)
        have hpos : (1 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hki
        have hif : (if k i = 0 then (1 : ℝ) else 0) = 0 := by simp [h]
        rw [hif, neg_zero]
        linarith
    have h1 : -(∑ i ∈ Finset.range m, (if k i = 0 then (1 : ℝ) else 0)) ≤
        ∑ i ∈ Finset.range m, ((k i : ℝ) - 1) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum hterm
    have h2 : (∑ i ∈ Finset.range m, (if k i = 0 then (1 : ℝ) else 0)) ≤ (Z : ℝ) := by
      rw [Finset.sum_boole]
      have hsub : ((Finset.range m).filter fun i => k i = 0) ⊆
          ((Finset.range n).filter fun i => k i = 0) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        exact ⟨lt_of_lt_of_le hi.1 hm, hi.2⟩
      have hcard_le : zeroCount k m ≤ rowZeroCount x := by
        have h1 : zeroCount k m ≤ zeroCount k n :=
          Finset.card_le_card hsub
        rwa [zeroCount_arrangedWord_eq n x p] at h1
      exact_mod_cast hcard_le
    have : -(Z : ℝ) ≤ -(∑ i ∈ Finset.range m, (if k i = 0 then (1 : ℝ) else 0)) := by
      linarith
    exact le_trans this h1
  exact abs_le.mpr ⟨hlower, hupper⟩

private lemma abs_arrangedPath_le_rowZeroCount {n : ℕ} {r : ℝ} (hr : 0 < r)
    (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (hsum : ∑ i, x i + 1 = n) :
    ∀ u : I, |arrangedPath r (x, p) u| ≤ (rowZeroCount x : ℝ) / r := by
  intro u
  let m : ℕ := ⌊(n : ℝ) * (u : ℝ)⌋₊
  have hm : m ≤ n := by
    have hu : (u : ℝ) ≤ 1 := u.2.2
    have hmul : (n : ℝ) * (u : ℝ) ≤ (n : ℝ) := by
      simpa using mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)
    have hfloor : ⌊(n : ℝ) * (u : ℝ)⌋₊ ≤ ⌊(n : ℝ)⌋₊ := Nat.floor_mono hmul
    simpa [m] using hfloor
  have hwalk := abs_wordWalk_le_rowZeroCount x p hsum hm
  dsimp [arrangedPath, wordPath, m]
  rw [abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right hwalk hr.le

private noncomputable def supAbs (f : D 1 ℝ) : ℝ := ⨆ u : I, |f u|

private lemma bddAbove_range_abs (f : D 1 ℝ) :
    BddAbove (Set.range fun u : I => |f u|) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  let t0 : I := ⟨0, by norm_num⟩
  refine ⟨|f t0| + C, ?_⟩
  rintro _ ⟨u, rfl⟩
  have hd : dist (f u) (f t0) ≤ C := hC u t0
  have hdu : |f u - f t0| ≤ C := by
    simpa [Real.dist_eq] using hd
  calc
    |f u| = |(f u - f t0) + f t0| := by ring_nf
    _ ≤ |f u - f t0| + |f t0| := abs_add_le _ _
    _ ≤ C + |f t0| := by linarith
    _ = |f t0| + C := by ring

private lemma abs_supAbs_sub_le_iSup_dist (f g : D 1 ℝ) (lam : TimeChange 1) :
    |supAbs f - supAbs g| ≤ ⨆ t : I, dist (f t) (g (lam t)) := by
  let t0 : I := ⟨0, by norm_num⟩
  let d : ℝ := ⨆ t : I, dist (f t) (g (lam t))
  have hdbdd : BddAbove (Set.range fun t : I => dist (f t) (g (lam t))) :=
    bddAbove_range_dist f g lam
  have hd (t : I) : dist (f t) (g (lam t)) ≤ d := le_ciSup hdbdd t
  have hgbddLam : BddAbove (Set.range fun t : I => |g (lam t)|) := by
    obtain ⟨b, hb⟩ := bddAbove_range_abs g
    refine ⟨b, ?_⟩
    rintro _ ⟨t, rfl⟩
    exact hb ⟨lam t, rfl⟩
  have hcomp : (⨆ t : I, |g (lam t)|) = ⨆ t : I, |g t| :=
    Equiv.iSup_comp (g := fun t : I => |g t|) lam.toEquiv
  have hup₁ : supAbs f ≤ d + supAbs g := by
    change (⨆ u : I, |f u|) ≤ d + (⨆ t : I, |g t|)
    rw [← hcomp]
    refine csSup_le ⟨_, ⟨t0, rfl⟩⟩ ?_
    rintro _ ⟨t, rfl⟩
    have htri : |f t| - |g (lam t)| ≤ |f t - g (lam t)| :=
      abs_sub_abs_le_abs_sub (f t) (g (lam t))
    have hdabs : |f t - g (lam t)| ≤ d := by
      simpa [Real.dist_eq] using hd t
    have hg_le : |g (lam t)| ≤ ⨆ s : I, |g (lam s)| := le_ciSup hgbddLam t
    linarith
  have hup₂ : supAbs g ≤ d + supAbs f := by
    change (⨆ t : I, |g t|) ≤ d + (⨆ s : I, |f s|)
    rw [← hcomp]
    refine csSup_le ⟨_, ⟨t0, rfl⟩⟩ ?_
    rintro _ ⟨t, rfl⟩
    have htri : |g (lam t)| - |f t| ≤ |g (lam t) - f t| :=
      abs_sub_abs_le_abs_sub (g (lam t)) (f t)
    have hdabs : |f t - g (lam t)| ≤ d := by
      simpa [Real.dist_eq] using hd t
    have hdabs' : |g (lam t) - f t| ≤ d := by
      simpa [abs_sub_comm] using hdabs
    have hf_le : |f t| ≤ ⨆ s : I, |f s| := le_ciSup (bddAbove_range_abs f) t
    linarith
  rw [abs_le]
  constructor <;> linarith

private lemma lipschitzWith_one_supAbs :
    LipschitzWith 1 supAbs := by
  apply LipschitzWith.mk_one
  intro f g
  rw [dist_eq_j1Dist]
  change |supAbs f - supAbs g| ≤ j1Dist f g
  rw [j1Dist]
  refine le_csInf ⟨_, ⟨OrderIso.refl _, rfl⟩⟩ ?_
  rintro x ⟨lam, rfl⟩
  exact (abs_supAbs_sub_le_iSup_dist f g lam).trans (le_max_right _ _)

private lemma abs_le_supAbs (f : D 1 ℝ) (u : I) : |f u| ≤ supAbs f :=
  le_ciSup (bddAbove_range_abs f) u

private lemma supAbs_le_of_forall {f : D 1 ℝ} {a : ℝ} (h : ∀ u : I, |f u| ≤ a) :
    supAbs f ≤ a := by
  rw [supAbs]
  refine csSup_le ⟨_, ⟨(⟨0, by norm_num⟩ : I), rfl⟩⟩ ?_
  rintro _ ⟨u, rfl⟩
  exact h u

private lemma eventually_measure_zeroCount_le_of_tendstoInDistribution
    {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)}
    [∀ j, IsProbabilityMeasure (ν j)] [∀ j, IsProbabilityMeasure (arrangedLaw (ν j))]
    (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ f ∂Q, ∃ t, f t ≠ 0)
    (hpath : TendstoInDistribution (fun j ω => arrangedPath (r j) ω) atTop (fun f => f)
      (fun j => arrangedLaw (ν j)) Q)
    (K : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, arrangedLaw (ν j)
      {ω | zeroCount (arrangedWord ω.1 ω.2) (N j) ≤ K} ≤ ENNReal.ofReal η := by
  classical
  let s : ℕ → Set (D 1 ℝ) := fun n => {f | supAbs f ≤ (1 / ((n : ℝ) + 1))}
  have hs_meas : ∀ n, MeasurableSet (s n) := fun n =>
    (isClosed_le lipschitzWith_one_supAbs.continuous continuous_const).measurableSet
  have hAnti : Antitone s := by
    intro m n hmn f hf
    dsimp [s] at hf ⊢
    refine le_trans hf ?_
    have hpos1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    exact one_div_le_one_div_of_le hpos1 (by exact_mod_cast Nat.succ_le_succ hmn)
  have hInter : (⋂ n, s n) = {f : D 1 ℝ | ∀ u : I, f u = 0} := by
    ext f
    constructor
    · intro hf u
      by_contra hu
      have hpos : 0 < |f u| := abs_pos.mpr hu
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / |f u|)
      have hle : supAbs f ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter.mp hf n
      have hfu : |f u| ≤ supAbs f := abs_le_supAbs f u
      have hlt : 1 / ((n : ℝ) + 1) < |f u| := by
        have h1 : (1 : ℝ) / |f u| < (n : ℝ) + 1 := by
          have : (n : ℝ) < (n : ℝ) + 1 := by linarith
          have : (1 : ℝ) / |f u| < (n : ℝ) := by exact_mod_cast hn
          linarith
        have hpos_inv : (0 : ℝ) < 1 / |f u| := by positivity
        have hrecip := one_div_lt_one_div_of_lt hpos_inv h1
        simpa [one_div_one_div] using hrecip
      linarith
    · intro hf
      rw [Set.mem_iInter]
      intro n
      dsimp [s]
      have hsup0 : supAbs f = 0 := by
        apply le_antisymm
        · rw [supAbs]
          refine csSup_le ⟨_, ⟨(⟨0, by norm_num⟩ : I), rfl⟩⟩ ?_
          rintro _ ⟨u, rfl⟩
          simp [hf u]
        · rw [supAbs]
          exact le_csSup (bddAbove_range_abs f)
            ⟨(⟨0, by norm_num⟩ : I), by
              have hf' : ∀ u : I, f u = 0 := hf
              show |f (⟨0, by norm_num⟩ : I)| = 0
              rw [hf' (⟨0, by norm_num⟩ : I)]
              norm_num⟩
      rw [hsup0]
      positivity
  have hQzero : Q {f : D 1 ℝ | ∀ u : I, f u = 0} = 0 := by
    have h := ae_iff.mp hQ
    convert h using 2
    ext f
    simp
  have hlimQ : Tendsto (fun n => Q (s n)) atTop (𝓝 0) := by
    have hlim := tendsto_measure_iInter_atTop (μ := Q) (s := s)
      (fun n => (hs_meas n).nullMeasurableSet) hAnti ⟨0, measure_ne_top Q _⟩
    have hlim0 : Q (⋂ n, s n) = 0 := by rw [hInter, hQzero]
    simpa [hlim0, Function.comp_def] using hlim
  have hevQ : ∀ᶠ n in atTop, Q (s n) < ENNReal.ofReal (η / 2) :=
    hlimQ.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp hevQ
  let a : ℝ := 1 / ((n0 : ℝ) + 1)
  have hapos : 0 < a := by dsimp [a]; positivity
  let F : Set (D 1 ℝ) := {f | supAbs f ≤ a}
  have hFclosed : IsClosed F :=
    isClosed_le lipschitzWith_one_supAbs.continuous continuous_const
  let P : ℕ → ProbabilityMeasure (D 1 ℝ) := fun j =>
    ⟨(arrangedLaw (ν j)).map (arrangedPath (r j)), inferInstance⟩
  let Qpm : ProbabilityMeasure (D 1 ℝ) := ⟨Q, inferInstance⟩
  have hPQ : Tendsto P atTop (𝓝 Qpm) := by
    simpa [P, Qpm, Measure.map_id] using hpath.tendsto
  have hport := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hPQ hFclosed
  have hQF : (Qpm : Measure (D 1 ℝ)) F < ENNReal.ofReal (η / 2) := by
    simpa [Qpm, F, s, a] using hn0 n0 le_rfl
  have hlimsup_lt :
      atTop.limsup (fun j => (P j : Measure (D 1 ℝ)) F) < ENNReal.ofReal (η / 2) :=
    lt_of_le_of_lt hport hQF
  have hev_bound : ∀ᶠ j in atTop, (P j : Measure (D 1 ℝ)) F < ENNReal.ofReal (η / 2) :=
    eventually_lt_of_limsup_lt hlimsup_lt
  have hsum_arranged : ∀ j, ∀ᵐ ω ∂arrangedLaw (ν j),
      ∑ i, ω.1 i + 1 = N j := by
    intro j
    have hnull : ν j {x : Fin (N j) → ℕ | ¬ (∑ i, x i + 1 = N j)} = 0 :=
      ae_iff.mp (hsum j)
    have hprod : arrangedLaw (ν j)
        {ω : (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)) | ¬ (∑ i, ω.1 i + 1 = N j)} = 0 := by
      rw [arrangedLaw]
      have hset : {ω : (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)) | ¬ (∑ i, ω.1 i + 1 = N j)} =
          {x : Fin (N j) → ℕ | ¬ (∑ i, x i + 1 = N j)} ×ˢ
            (univ : Set (Equiv.Perm (Fin (N j)))) := by
        ext ω; simp
      rw [hset, Measure.prod_prod, hnull, zero_mul]
    exact ae_iff.mpr hprod
  have hr_ev : ∀ᶠ j in atTop, (1 : ℝ) ≤ r j ∧ (K : ℝ) / a ≤ r j := by
    have h := hr.eventually (eventually_ge_atTop (max 1 ((K : ℝ) / a)))
    filter_upwards [h] with j hj
    exact ⟨le_trans (le_max_left _ _) hj, le_trans (le_max_right _ _) hj⟩
  filter_upwards [hev_bound, hr_ev] with j hjF hRj
  have hrpos : 0 < r j := lt_of_lt_of_le (by norm_num) hRj.1
  let S : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
    {ω | zeroCount (arrangedWord ω.1 ω.2) (N j) ≤ K}
  let T : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
    {ω | ¬ (∑ i, ω.1 i + 1 = N j)}
  have hST : arrangedLaw (ν j) S ≤
      arrangedLaw (ν j) ((fun ω => arrangedPath (r j) ω) ⁻¹' F) := by
    have hsub : S ⊆ (fun ω => arrangedPath (r j) ω) ⁻¹' F ∪ T := by
      intro ω hω
      by_cases hsumω : ∑ i, ω.1 i + 1 = N j
      · left
        have hω' : zeroCount (arrangedWord ω.1 ω.2) (N j) ≤ K := hω
        have hz_eq : zeroCount (arrangedWord ω.1 ω.2) (N j) = rowZeroCount ω.1 :=
          zeroCount_arrangedWord_eq (N j) ω.1 ω.2
        have hzK : rowZeroCount ω.1 ≤ K := by
          rwa [← hz_eq]
        have hZle : (rowZeroCount ω.1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hzK
        have hKr : (K : ℝ) / a ≤ r j := hRj.2
        have hdiv : (rowZeroCount ω.1 : ℝ) / r j ≤ a := by
          rw [div_le_iff₀ hrpos]
          have hmul : (K : ℝ) ≤ a * r j := by
            have := mul_le_mul_of_nonneg_left hKr hapos.le
            have hcancel : a * ((K : ℝ) / a) = (K : ℝ) := by field_simp [hapos.ne']
            rwa [hcancel] at this
          nlinarith
        have hsup : supAbs (arrangedPath (r j) ω) ≤ a := by
          apply supAbs_le_of_forall
          intro u
          have hbound := abs_arrangedPath_le_rowZeroCount hrpos ω.1 ω.2 hsumω u
          exact le_trans hbound hdiv
        exact hsup
      · right
        exact hsumω
    calc
      arrangedLaw (ν j) S
          ≤ arrangedLaw (ν j) ((fun ω => arrangedPath (r j) ω) ⁻¹' F ∪ T) :=
            measure_mono hsub
      _ ≤ arrangedLaw (ν j) ((fun ω => arrangedPath (r j) ω) ⁻¹' F) + arrangedLaw (ν j) T :=
            measure_union_le _ _
      _ = arrangedLaw (ν j) ((fun ω => arrangedPath (r j) ω) ⁻¹' F) := by
            have hT0 : arrangedLaw (ν j) T = 0 := ae_iff.mp (hsum_arranged j)
            rw [hT0, add_zero]
  calc
    arrangedLaw (ν j) S
        ≤ arrangedLaw (ν j) ((fun ω => arrangedPath (r j) ω) ⁻¹' F) := hST
    _ = ((arrangedLaw (ν j)).map (arrangedPath (r j))) F := by
          rw [Measure.map_apply_of_aemeasurable (hpath.forall_aemeasurable j) hFclosed.measurableSet]
    _ = (P j : Measure (D 1 ℝ)) F := rfl
    _ ≤ ENNReal.ofReal (η / 2) := hjF.le
    _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal (by linarith)


private def permPrefix {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n)) (b : ℕ) : ℝ :=
  ∑ i : Fin n, if (i : ℕ) < b then (if x (p i) = 0 then (1 : ℝ) else 0) else 0

private lemma permPrefix_eq_zeroCount {n : ℕ} {x : Fin n → ℕ} {p : Equiv.Perm (Fin n)}
    {b : ℕ} (hb : b ≤ n) :
    permPrefix x p b = (zeroCount (arrangedWord x p) b : ℝ) := by
  classical
  have hsum : (∑ i : Fin n, (if (i : ℕ) < b then
        (if x (p i) = 0 then (1 : ℝ) else 0) else 0)) =
      ∑ i : Fin n, (if (i : ℕ) < b ∧ arrangedWord x p i = 0 then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro i _
    by_cases hib : (i : ℕ) < b
    · have hin : (i : ℕ) < n := i.isLt
      simp [hib, arrangedWord, hin]
    · simp [hib]
  have hcard : (Finset.univ.filter fun i : Fin n =>
        (i : ℕ) < b ∧ arrangedWord x p i = 0).card =
      ((Finset.range b).filter fun j => arrangedWord x p j = 0).card := by
    refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_filter, Finset.mem_range]
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨⟨j, lt_of_lt_of_le hj.1 hb⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
  calc
    permPrefix x p b = ∑ i : Fin n, (if (i : ℕ) < b then
        (if x (p i) = 0 then (1 : ℝ) else 0) else 0) := rfl
    _ = ∑ i : Fin n, (if (i : ℕ) < b ∧ arrangedWord x p i = 0 then (1 : ℝ) else 0) := hsum
    _ = ((Finset.univ.filter fun i : Fin n =>
          (i : ℕ) < b ∧ arrangedWord x p i = 0).card : ℝ) := by
          rw [Finset.sum_boole]
    _ = ((Finset.range b).filter fun j => arrangedWord x p j = 0).card := by
          exact_mod_cast hcard
    _ = (zeroCount (arrangedWord x p) b : ℝ) := rfl

private lemma permPrefix_eq_sum_wY {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    (b : ℕ) :
    permPrefix x p b = ∑ i : Fin n,
      (if (i : ℕ) < b then (1 : ℝ) else 0) *
        (if x (p i) = 0 then (1 : ℝ) else 0) := by
  unfold permPrefix
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : (i : ℕ) < b <;> simp [h]

private lemma permPrefix_mono {n : ℕ} (x : Fin n → ℕ) (p : Equiv.Perm (Fin n))
    {b b' : ℕ} (hbb : b ≤ b') : permPrefix x p b ≤ permPrefix x p b' := by
  apply Finset.sum_le_sum
  intro i _
  by_cases hb : (i : ℕ) < b
  · have hb' : (i : ℕ) < b' := lt_of_lt_of_le hb hbb
    simp [hb, hb']
  · by_cases hb' : (i : ℕ) < b'
    · simp [hb, hb']
      split_ifs <;> norm_num
    · simp [hb, hb']

private lemma sum_fin_indicator_lt {n b : ℕ} (hb : b ≤ n) :
    (∑ i : Fin n, (if (i : ℕ) < b then (1 : ℝ) else 0)) = (b : ℝ) := by
  classical
  rw [Finset.sum_boole]
  have hcard : (Finset.univ.filter fun i : Fin n => (i : ℕ) < b).card =
      (Finset.range b).card := by
    refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Finset.mem_range]
      exact hi
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨⟨j, lt_of_lt_of_le hj hb⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hj
  rw [hcard, Finset.card_range]

private lemma perm_fiber_apply_card_eq {n : ℕ} (i : Fin n) (a b : Fin n) :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) => p i = a).card =
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) => p i = b).card := by
  classical
  let τ : Equiv.Perm (Fin n) := Equiv.swap b a
  refine Finset.card_bij (fun p _ => τ * p) ?_ ?_ ?_
  · intro p hp
    have hpi : p i = a := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change τ (p i) = b
    rw [hpi]
    exact Equiv.swap_apply_right b a
  · intro p₁ _ p₂ _ h
    exact mul_left_cancel h
  · intro q hq
    have hqi : q i = b := (Finset.mem_filter.mp hq).2
    refine ⟨τ.symm * q, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change τ.symm (q i) = a
      rw [hqi]
      exact Equiv.swap_apply_left b a
    · apply Equiv.ext
      intro x
      change τ (τ.symm (q x)) = q x
      exact τ.apply_symm_apply (q x)

private lemma perm_fiber_pair_card_eq {n : ℕ} {i j : Fin n} (_hij : i ≠ j)
    {a b a' b' : Fin n} (hab : a ≠ b) (ha'b' : a' ≠ b') :
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) => p i = a ∧ p j = b).card =
    (Finset.univ.filter fun p : Equiv.Perm (Fin n) => p i = a' ∧ p j = b').card := by
  classical
  let sP : Equiv.Perm (Fin n) := Equiv.swap a' a
  let c : Fin n := sP b'
  have hc_ne : c ≠ a := by
    intro h
    have h1 : sP b' = a := h
    have h2 : sP b' = sP a' := by rw [h1, Equiv.swap_apply_left]
    exact ha'b' (sP.injective h2.symm)
  let τ : Equiv.Perm (Fin n) := Equiv.swap c b * sP
  have hτa : τ a' = a := by
    change Equiv.swap c b (sP a') = a
    rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne hc_ne.symm hab
  have hτb : τ b' = b := by
    change Equiv.swap c b (sP b') = b
    exact Equiv.swap_apply_left c b
  have hτsymm_a : τ.symm a = a' := by
    simpa using (congrArg τ.symm hτa).symm
  have hτsymm_b : τ.symm b = b' := by
    simpa using (congrArg τ.symm hτb).symm
  refine Finset.card_bij (fun p _ => τ.symm * p) ?_ ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · change τ.symm (p i) = a'
      rw [hp'.1, hτsymm_a]
    · change τ.symm (p j) = b'
      rw [hp'.2, hτsymm_b]
  · intro p₁ _ p₂ _ h
    exact mul_left_cancel h
  · intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    refine ⟨τ * q, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · change τ (q i) = a
        rw [hq'.1, hτa]
      · change τ (q j) = b
        rw [hq'.2, hτb]
    · apply Equiv.ext
      intro x
      change τ.symm (τ (q x)) = q x
      exact Equiv.symm_apply_apply τ (q x)

private lemma sum_perm_indicator_apply {n : ℕ} (hn : 0 < n) (x : Fin n → ℕ)
    (i : Fin n) :
    (∑ p : Equiv.Perm (Fin n), (if x (p i) = 0 then (1 : ℝ) else 0)) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ)) := by
  classical
  let y : Fin n → ℝ := fun a => if x a = 0 then (1 : ℝ) else 0
  let fiber : Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun a => Finset.univ.filter fun p => p i = a
  let a0 : Fin n := ⟨0, hn⟩
  let c : ℝ := ((fiber a0).card : ℝ)
  let C : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hcard_eq : ∀ a : Fin n, (fiber a).card = (fiber a0).card :=
    fun a => perm_fiber_apply_card_eq i a a0
  have hC : C = (n : ℝ) * c := by
    have hnat := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (f := fun p : Equiv.Perm (Fin n) => p i)
      (t := (Finset.univ : Finset (Fin n)))
      (by intro p _; simp)
    have hnat' : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ∑ a : Fin n, (fiber a).card := by
      simpa [fiber] using hnat
    have hreal : C = ∑ a : Fin n, ((fiber a).card : ℝ) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) hnat'
      simpa [C] using this
    calc
      C = ∑ a : Fin n, ((fiber a).card : ℝ) := hreal
      _ = ∑ a : Fin n, c := by
            apply Finset.sum_congr rfl
            intro a _
            rw [hcard_eq a]
      _ = (n : ℝ) * c := by simp
  have hsum : (∑ p : Equiv.Perm (Fin n), y (p i)) = c * (rowZeroCount x : ℝ) := by
    calc
      (∑ p : Equiv.Perm (Fin n), y (p i))
          = ∑ p : Equiv.Perm (Fin n), ∑ a : Fin n,
              (if p i = a then y a else 0) := by
            apply Finset.sum_congr rfl
            intro p _
            simp
      _ = ∑ a : Fin n, ∑ p : Equiv.Perm (Fin n),
              (if p i = a then y a else 0) := Finset.sum_comm
      _ = ∑ a : Fin n, ((fiber a).card : ℝ) * y a := by
            apply Finset.sum_congr rfl
            intro a _
            rw [← Finset.sum_filter]
            change (∑ p ∈ fiber a, y a) = _
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = c * ∑ a : Fin n, y a := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro a _
            rw [hcard_eq a]
      _ = c * (rowZeroCount x : ℝ) := by
            congr 1
            change (∑ a : Fin n, (if x a = 0 then (1 : ℝ) else 0)) = (rowZeroCount x : ℝ)
            rw [Finset.sum_boole]
            rfl
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  calc
    (∑ p : Equiv.Perm (Fin n), (if x (p i) = 0 then (1 : ℝ) else 0))
        = c * (rowZeroCount x : ℝ) := hsum
    _ = ((n : ℝ) * c) * ((rowZeroCount x : ℝ) / (n : ℝ)) := by
          field_simp [hnR]
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          ((rowZeroCount x : ℝ) / (n : ℝ)) := by
          rw [← hC]

private lemma sum_perm_indicator_pair {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℕ)
    {i j : Fin n} (hij : i ≠ j) :
    (∑ p : Equiv.Perm (Fin n),
      (if x (p i) = 0 then (1 : ℝ) else 0) *
      (if x (p j) = 0 then (1 : ℝ) else 0)) =
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
      (((rowZeroCount x : ℝ) * ((rowZeroCount x : ℝ) - 1)) /
        ((n : ℝ) * ((n : ℝ) - 1))) := by
  classical
  let y : Fin n → ℝ := fun a => if x a = 0 then (1 : ℝ) else 0
  let pairFiber : Fin n → Fin n → Finset (Equiv.Perm (Fin n)) :=
    fun a b => Finset.univ.filter fun p => p i = a ∧ p j = b
  let a0 : Fin n := ⟨0, by omega⟩
  let b0 : Fin n := ⟨1, by omega⟩
  have ha0b0 : a0 ≠ b0 := by
    intro h
    have := congrArg Fin.val h
    simp [a0, b0] at this
  let c : ℝ := ((pairFiber a0 b0).card : ℝ)
  let C : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hcard_pair : ∀ a b : Fin n, a ≠ b →
      (pairFiber a b).card = (pairFiber a0 b0).card :=
    fun a b hab => perm_fiber_pair_card_eq hij hab ha0b0
  have hcard_self : ∀ a : Fin n, pairFiber a a = ∅ := by
    intro a
    ext p
    simp only [pairFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro h
    exact hij (p.injective (h.1.trans h.2.symm))
  have hcard_b : ∀ a b : Fin n,
      ((pairFiber a b).card : ℝ) = if b = a then 0 else c := by
    intro a b
    by_cases hba : b = a
    · rw [hba]
      simp [hcard_self a]
    · have hab : a ≠ b := Ne.symm hba
      have h := hcard_pair a b hab
      simp [hba, c, h]
  have hC : C = (n : ℝ) * ((n : ℝ) - 1) * c := by
    have hnat := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (f := fun p : Equiv.Perm (Fin n) => (p i, p j))
      (t := (Finset.univ : Finset (Fin n × Fin n)))
      (by intro p _; simp)
    have hnat' : (Finset.univ : Finset (Equiv.Perm (Fin n))).card =
        ∑ ab : Fin n × Fin n,
          (Finset.univ.filter fun p : Equiv.Perm (Fin n) => (p i, p j) = ab).card := by
      simpa using hnat
    have hreal : C = ∑ ab : Fin n × Fin n,
        ((Finset.univ.filter fun p : Equiv.Perm (Fin n) => (p i, p j) = ab).card : ℝ) := by
      have := congrArg (fun k : ℕ => (k : ℝ)) hnat'
      simpa [C] using this
    have hprod : (∑ ab : Fin n × Fin n,
        ((Finset.univ.filter fun p : Equiv.Perm (Fin n) => (p i, p j) = ab).card : ℝ)) =
        ∑ a : Fin n, ∑ b : Fin n, ((pairFiber a b).card : ℝ) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      have hfilt : (Finset.univ.filter fun p : Equiv.Perm (Fin n) =>
          (p i, p j) = (a, b)) = pairFiber a b := by
        ext p
        simp [pairFiber, Prod.mk.injEq]
      rw [hfilt]
    have hinner : ∀ a : Fin n,
        (∑ b : Fin n, ((pairFiber a b).card : ℝ)) = ((n : ℝ) - 1) * c := by
      intro a
      calc
        (∑ b : Fin n, ((pairFiber a b).card : ℝ))
            = ∑ b : Fin n, (if b = a then (0 : ℝ) else c) := by
              apply Finset.sum_congr rfl
              intro b _
              exact hcard_b a b
        _ = (∑ b : Fin n, c) - c := by
              have h1 : (∑ b : Fin n, (if b = a then (0 : ℝ) else c)) =
                  ∑ b : Fin n, (c + (if b = a then (-c) else 0)) := by
                apply Finset.sum_congr rfl
                intro b _
                split_ifs <;> ring
              rw [h1, Finset.sum_add_distrib]
              have h2 : (∑ b : Fin n, (if b = a then (-c) else 0)) = -c := by simp
              rw [h2]
              simp
              ring
        _ = ((n : ℝ) - 1) * c := by
              simp
              ring
    calc
      C = ∑ a : Fin n, ∑ b : Fin n, ((pairFiber a b).card : ℝ) := by
            rw [hreal, hprod]
      _ = ∑ a : Fin n, ((n : ℝ) - 1) * c := by
            apply Finset.sum_congr rfl
            intro a _
            exact hinner a
      _ = (n : ℝ) * (((n : ℝ) - 1) * c) := by simp
      _ = (n : ℝ) * ((n : ℝ) - 1) * c := by ring
  have hsum_pair : (∑ p : Equiv.Perm (Fin n), y (p i) * y (p j)) =
      c * (((rowZeroCount x : ℝ) ^ 2) - (rowZeroCount x : ℝ)) := by
    have hpt : ∀ p : Equiv.Perm (Fin n),
        (∑ a : Fin n, ∑ b : Fin n,
          (if p i = a ∧ p j = b then y a * y b else (0 : ℝ))) = y (p i) * y (p j) := by
      intro p
      rw [Finset.sum_eq_single (p i)]
      · rw [Finset.sum_eq_single (p j)]
        · simp
        · intro b _ hb
          have hpb : p j ≠ b := fun h => hb h.symm
          simp [hpb]
        · intro hnot
          exact absurd (Finset.mem_univ _) hnot
      · intro a _ ha
        apply Finset.sum_eq_zero
        intro b _
        have hpa : p i ≠ a := fun h => ha h.symm
        simp [hpa]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    have hterm : ∀ a b : Fin n,
        (∑ p : Equiv.Perm (Fin n),
          (if p i = a ∧ p j = b then y a * y b else (0 : ℝ))) =
        ((pairFiber a b).card : ℝ) * (y a * y b) := by
      intro a b
      rw [← Finset.sum_filter]
      change (∑ p ∈ pairFiber a b, y a * y b) = _
      rw [Finset.sum_const, nsmul_eq_mul]
    calc
      (∑ p : Equiv.Perm (Fin n), y (p i) * y (p j))
          = ∑ p : Equiv.Perm (Fin n), ∑ a : Fin n, ∑ b : Fin n,
              (if p i = a ∧ p j = b then y a * y b else (0 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro p _
            exact (hpt p).symm
      _ = ∑ a : Fin n, ∑ p : Equiv.Perm (Fin n), ∑ b : Fin n,
              (if p i = a ∧ p j = b then y a * y b else (0 : ℝ)) := Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ p : Equiv.Perm (Fin n),
              (if p i = a ∧ p j = b then y a * y b else (0 : ℝ)) := by
            apply Finset.sum_congr rfl
            intro a _
            exact Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, ((pairFiber a b).card : ℝ) * (y a * y b) := by
            apply Finset.sum_congr rfl
            intro a _
            apply Finset.sum_congr rfl
            intro b _
            exact hterm a b
      _ = c * (((rowZeroCount x : ℝ) ^ 2) - (rowZeroCount x : ℝ)) := by
            have hy_sum : (∑ a : Fin n, y a) = (rowZeroCount x : ℝ) := by
              change (∑ a : Fin n, (if x a = 0 then (1 : ℝ) else 0)) = (rowZeroCount x : ℝ)
              rw [Finset.sum_boole]
              rfl
            have hy_sq : ∀ a : Fin n, y a * y a = y a := by
              intro a
              by_cases h : x a = 0 <;> simp [y, h]
            have hinner : ∀ a : Fin n,
                (∑ b : Fin n, ((pairFiber a b).card : ℝ) * (y a * y b)) =
                  c * (y a * (rowZeroCount x : ℝ) - y a * y a) := by
              intro a
              calc
                (∑ b : Fin n, ((pairFiber a b).card : ℝ) * (y a * y b))
                    = ∑ b : Fin n, (if b = a then (0 : ℝ) else c) * (y a * y b) := by
                      apply Finset.sum_congr rfl
                      intro b _
                      rw [hcard_b a b]
                _ = ∑ b : Fin n, (c * (y a * y b) -
                      (if b = a then c * (y a * y b) else 0)) := by
                      apply Finset.sum_congr rfl
                      intro b _
                      split_ifs <;> ring
                _ = (∑ b : Fin n, c * (y a * y b)) -
                      ∑ b : Fin n, (if b = a then c * (y a * y b) else 0) := by
                      rw [Finset.sum_sub_distrib]
                _ = c * (y a * (rowZeroCount x : ℝ)) - c * (y a * y a) := by
                      congr 1
                      · rw [← Finset.mul_sum]
                        congr 1
                        rw [← Finset.mul_sum, hy_sum]
                      · simp
                _ = c * (y a * (rowZeroCount x : ℝ) - y a * y a) := by ring
            calc
              (∑ a : Fin n, ∑ b : Fin n, ((pairFiber a b).card : ℝ) * (y a * y b))
                  = ∑ a : Fin n, c * (y a * (rowZeroCount x : ℝ) - y a * y a) := by
                    apply Finset.sum_congr rfl
                    intro a _
                    exact hinner a
              _ = c * (∑ a : Fin n, (y a * (rowZeroCount x : ℝ) - y a * y a)) := by
                    rw [Finset.mul_sum]
              _ = c * (((rowZeroCount x : ℝ) ^ 2) - (rowZeroCount x : ℝ)) := by
                    congr 1
                    rw [Finset.sum_sub_distrib]
                    have h1 : (∑ a : Fin n, y a * (rowZeroCount x : ℝ)) =
                        (rowZeroCount x : ℝ) * (rowZeroCount x : ℝ) := by
                      rw [← Finset.sum_mul, hy_sum]
                    have h2 : (∑ a : Fin n, y a * y a) = (rowZeroCount x : ℝ) := by
                      rw [← hy_sum]
                      apply Finset.sum_congr rfl
                      intro a _
                      exact hy_sq a
                    rw [h1, h2]
                    ring
  have hnR : (n : ℝ) ≠ 0 := by
    exact_mod_cast (show n ≠ 0 by omega)
  have hnm1R : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  calc
    (∑ p : Equiv.Perm (Fin n),
      (if x (p i) = 0 then (1 : ℝ) else 0) *
      (if x (p j) = 0 then (1 : ℝ) else 0))
        = c * (((rowZeroCount x : ℝ) ^ 2) - (rowZeroCount x : ℝ)) := hsum_pair
    _ = c * ((rowZeroCount x : ℝ) * ((rowZeroCount x : ℝ) - 1)) := by ring
    _ = ((n : ℝ) * ((n : ℝ) - 1) * c) *
          (((rowZeroCount x : ℝ) * ((rowZeroCount x : ℝ) - 1)) /
            ((n : ℝ) * ((n : ℝ) - 1))) := by
          field_simp [hnR, hnm1R]
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) *
          (((rowZeroCount x : ℝ) * ((rowZeroCount x : ℝ) - 1)) /
            ((n : ℝ) * ((n : ℝ) - 1))) := by
          rw [← hC]

private lemma sum_sq_permPrefix_sub_le {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℕ)
    {b : ℕ} (hb : b ≤ n) :
    (∑ p : Equiv.Perm (Fin n),
      (permPrefix x p b - (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))) ^ 2) ≤
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (rowZeroCount x : ℝ) := by
  classical
  let C : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  let Z : ℝ := (rowZeroCount x : ℝ)
  let pbar : ℝ := Z / (n : ℝ)
  let w : Fin n → ℝ := fun i => if (i : ℕ) < b then (1 : ℝ) else 0
  let Y : Fin n → Equiv.Perm (Fin n) → ℝ := fun i p =>
    if x (p i) = 0 then (1 : ℝ) else 0
  have hnpos : 0 < n := by omega
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hsub : ∀ p : Equiv.Perm (Fin n),
      permPrefix x p b - (b : ℝ) * pbar =
        ∑ i : Fin n, w i * (Y i p - pbar) := by
    intro p
    rw [permPrefix_eq_sum_wY]
    have hw : (∑ i : Fin n, w i) = (b : ℝ) := sum_fin_indicator_lt hb
    calc
      (∑ i : Fin n, w i * Y i p) - (b : ℝ) * pbar
          = (∑ i : Fin n, w i * Y i p) - (∑ i : Fin n, w i) * pbar := by rw [hw]
      _ = ∑ i : Fin n, (w i * Y i p - w i * pbar) := by
            rw [Finset.sum_mul, Finset.sum_sub_distrib]
      _ = ∑ i : Fin n, w i * (Y i p - pbar) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
  have hexpand : ∀ p : Equiv.Perm (Fin n),
      (permPrefix x p b - (b : ℝ) * pbar) ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, (w i * w j) *
          ((Y i p - pbar) * (Y j p - pbar)) := by
    intro p
    rw [hsub p, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdiag : ∀ i : Fin n,
      (∑ p : Equiv.Perm (Fin n), (Y i p - pbar) * (Y i p - pbar)) ≤ C * pbar := by
    intro i
    have hS : (∑ p : Equiv.Perm (Fin n), Y i p) = C * pbar := by
      simpa only [Y, C, pbar, Z] using sum_perm_indicator_apply hnpos x i
    have hterm : ∀ p : Equiv.Perm (Fin n),
        (Y i p - pbar) * (Y i p - pbar) =
          Y i p - 2 * pbar * Y i p + pbar ^ 2 := by
      intro p
      dsimp [Y]
      by_cases h : x (p i) = 0 <;> simp [h] <;> ring
    calc
      (∑ p : Equiv.Perm (Fin n), (Y i p - pbar) * (Y i p - pbar))
          = ∑ p : Equiv.Perm (Fin n), (Y i p - 2 * pbar * Y i p + pbar ^ 2) := by
            apply Finset.sum_congr rfl
            intro p _
            exact hterm p
      _ = (∑ p : Equiv.Perm (Fin n), Y i p) -
            2 * pbar * (∑ p : Equiv.Perm (Fin n), Y i p) +
            C * pbar ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have hconst : (∑ p : Equiv.Perm (Fin n), pbar ^ 2) = C * pbar ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
              simp [C]
            rw [hconst]
      _ = C * pbar - 2 * pbar * (C * pbar) + C * pbar ^ 2 := by rw [hS]
      _ = C * (pbar - pbar ^ 2) := by ring
      _ ≤ C * pbar := by
            have hCnn : 0 ≤ C := Nat.cast_nonneg _
            have hsq : 0 ≤ pbar ^ 2 := sq_nonneg _
            nlinarith
  have hoff : ∀ i j : Fin n, i ≠ j →
      (∑ p : Equiv.Perm (Fin n), (Y i p - pbar) * (Y j p - pbar)) ≤ 0 := by
    intro i j hij
    have hSi : (∑ p : Equiv.Perm (Fin n), Y i p) = C * pbar := by
      simpa only [Y, C, pbar, Z] using sum_perm_indicator_apply hnpos x i
    have hSj : (∑ p : Equiv.Perm (Fin n), Y j p) = C * pbar := by
      simpa only [Y, C, pbar, Z] using sum_perm_indicator_apply hnpos x j
    have hSij : (∑ p : Equiv.Perm (Fin n), Y i p * Y j p) =
        C * (Z * (Z - 1) / ((n : ℝ) * ((n : ℝ) - 1))) := by
      simpa only [Y, C, Z] using sum_perm_indicator_pair hn x hij
    have hterm : ∀ p : Equiv.Perm (Fin n),
        (Y i p - pbar) * (Y j p - pbar) =
          Y i p * Y j p - pbar * Y i p - pbar * Y j p + pbar ^ 2 := by
      intro p
      ring
    have hZle : Z ≤ (n : ℝ) := by
      simpa [Z] using (by exact_mod_cast rowZeroCount_le n x : (rowZeroCount x : ℝ) ≤ (n : ℝ))
    have hZnn : 0 ≤ Z := Nat.cast_nonneg _
    have hrat : Z * (Z - 1) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ Z ^ 2 / (n : ℝ) ^ 2 := by
      have hnRpos : 0 < (n : ℝ) := by exact_mod_cast hnpos
      have hnm1pos : 0 < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hden1 : 0 < (n : ℝ) * ((n : ℝ) - 1) := mul_pos hnRpos hnm1pos
      have hden2 : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos hnRpos
      rw [div_le_div_iff₀ hden1 hden2]
      have hfac : Z ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) -
          Z * (Z - 1) * (n : ℝ) ^ 2 = (n : ℝ) * Z * ((n : ℝ) - Z) := by ring
      have hnonneg : 0 ≤ (n : ℝ) * Z * ((n : ℝ) - Z) :=
        mul_nonneg (mul_nonneg hnRpos.le hZnn) (sub_nonneg.mpr hZle)
      nlinarith
    calc
      (∑ p : Equiv.Perm (Fin n), (Y i p - pbar) * (Y j p - pbar))
          = ∑ p : Equiv.Perm (Fin n),
              (Y i p * Y j p - pbar * Y i p - pbar * Y j p + pbar ^ 2) := by
            apply Finset.sum_congr rfl
            intro p _
            exact hterm p
      _ = (∑ p : Equiv.Perm (Fin n), Y i p * Y j p) -
            pbar * (∑ p : Equiv.Perm (Fin n), Y i p) -
            pbar * (∑ p : Equiv.Perm (Fin n), Y j p) +
            C * pbar ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.mul_sum]
            have hconst : (∑ p : Equiv.Perm (Fin n), pbar ^ 2) = C * pbar ^ 2 := by
              rw [Finset.sum_const, nsmul_eq_mul]
              simp [C]
            rw [hconst]
      _ = C * (Z * (Z - 1) / ((n : ℝ) * ((n : ℝ) - 1))) -
            pbar * (C * pbar) - pbar * (C * pbar) + C * pbar ^ 2 := by
            rw [hSij, hSi, hSj]
      _ = C * (Z * (Z - 1) / ((n : ℝ) * ((n : ℝ) - 1)) - pbar ^ 2) := by ring
      _ = C * (Z * (Z - 1) / ((n : ℝ) * ((n : ℝ) - 1)) - Z ^ 2 / (n : ℝ) ^ 2) := by
            dsimp [pbar]; ring
      _ ≤ 0 := by
            have hCnn : 0 ≤ C := Nat.cast_nonneg _
            nlinarith [sub_nonpos.mpr hrat]
  calc
    (∑ p : Equiv.Perm (Fin n),
      (permPrefix x p b - (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))) ^ 2)
        = ∑ p : Equiv.Perm (Fin n), ∑ i : Fin n, ∑ j : Fin n,
            (w i * w j) * ((Y i p - pbar) * (Y j p - pbar)) := by
          apply Finset.sum_congr rfl
          intro p _
          exact hexpand p
    _ = ∑ i : Fin n, ∑ j : Fin n, (w i * w j) *
          (∑ p : Equiv.Perm (Fin n), (Y i p - pbar) * (Y j p - pbar)) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (if i = j then C * pbar else 0) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j _
          by_cases hij : i = j
          · subst hij
            simp only [ite_true]
            have hw0 : 0 ≤ w i := by
              dsimp [w]; split_ifs <;> norm_num
            have hw1 : w i * w i ≤ 1 := by
              dsimp [w]; split_ifs <;> norm_num
            have hCp : 0 ≤ C * pbar := mul_nonneg (Nat.cast_nonneg _)
              (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            have h1 : w i * w i *
                (∑ p : Equiv.Perm (Fin n), (Y i p - pbar) * (Y i p - pbar)) ≤
                (w i * w i) * (C * pbar) :=
              mul_le_mul_of_nonneg_left (hdiag i) (mul_nonneg hw0 hw0)
            have h2 : (w i * w i) * (C * pbar) ≤ 1 * (C * pbar) :=
              mul_le_mul_of_nonneg_right hw1 hCp
            nlinarith
          · simp only [hij, ite_false]
            have hw0 : 0 ≤ w i * w j := by
              dsimp [w]
              split_ifs <;> norm_num
            exact mul_nonpos_of_nonneg_of_nonpos hw0 (hoff i j hij)
    _ = ∑ i : Fin n, C * pbar := by
          apply Finset.sum_congr rfl
          intro i _
          simp
    _ = (n : ℝ) * (C * pbar) := by simp
    _ = C * Z := by
          dsimp [pbar]
          field_simp [hnR]
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * (rowZeroCount x : ℝ) := rfl

private lemma measure_permPrefix_dev_le {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℕ)
    {b : ℕ} (hb : b ≤ n) {τ : ℝ} (hτ : 0 < τ) :
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | τ < |permPrefix x p b - (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))|} ≤
    ENNReal.ofReal ((rowZeroCount x : ℝ) / τ ^ 2) := by
  classical
  let Cnat : ℕ := Fintype.card (Equiv.Perm (Fin n))
  let C : ℝ := (Cnat : ℝ)
  have hCpos : 0 < C := by
    have hpos : 0 < Cnat := Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin n)⟩
    change 0 < (Cnat : ℝ)
    exact_mod_cast hpos
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun p =>
    τ < |permPrefix x p b - (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))|
  have hset : {p : Equiv.Perm (Fin n) |
      τ < |permPrefix x p b - (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))|} = (S : Set _) := by
    ext p; simp [S]
  rw [hset, uniformOn_univ, Measure.count_apply_finset]
  have hmain : ((S.card : ℕ) : ℝ) ≤ C * ((rowZeroCount x : ℝ) / τ ^ 2) := by
    have h1 : (((S.card : ℕ) : ℝ)) * τ ^ 2 ≤ C * (rowZeroCount x : ℝ) := by
      have hcard : (((S.card : ℕ) : ℝ)) * τ ^ 2 = ∑ p ∈ S, τ ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsq : (∑ p ∈ S, τ ^ 2) ≤
          ∑ p ∈ S, (permPrefix x p b -
            (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))) ^ 2 := by
        apply Finset.sum_le_sum
        intro p hp
        have hlt : τ < |permPrefix x p b -
            (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))| := (Finset.mem_filter.mp hp).2
        have hsq' : τ ^ 2 ≤ |permPrefix x p b -
            (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))| ^ 2 := by
          nlinarith
        simpa [sq_abs] using hsq'
      have hsub : (∑ p ∈ S, (permPrefix x p b -
            (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))) ^ 2) ≤
          ∑ p : Equiv.Perm (Fin n), (permPrefix x p b -
            (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))) ^ 2 := by
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ => sq_nonneg _)
      calc
        (((S.card : ℕ) : ℝ)) * τ ^ 2 = ∑ p ∈ S, τ ^ 2 := hcard
        _ ≤ ∑ p ∈ S, (permPrefix x p b -
              (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))) ^ 2 := hsq
        _ ≤ ∑ p : Equiv.Perm (Fin n), (permPrefix x p b -
              (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))) ^ 2 := hsub
        _ ≤ C * (rowZeroCount x : ℝ) := by
              simpa [C] using sum_sq_permPrefix_sub_le hn x hb
    have hτ2 : 0 < τ ^ 2 := sq_pos_of_pos hτ
    have hdiv : (((S.card : ℕ) : ℝ)) ≤
        (C * (rowZeroCount x : ℝ)) / τ ^ 2 :=
      (le_div_iff₀ hτ2).mpr h1
    calc
      (((S.card : ℕ) : ℝ)) ≤ (C * (rowZeroCount x : ℝ)) / τ ^ 2 := hdiv
      _ = C * ((rowZeroCount x : ℝ) / τ ^ 2) := by ring
  have hfinal : (((S.card : ℕ) : ℝ)) / (Cnat : ℝ) ≤ (rowZeroCount x : ℝ) / τ ^ 2 := by
    rw [div_le_iff₀ hCpos]
    simpa [C, mul_comm] using hmain
  have ha_ne_top :
      ((S.card : ENNReal) / (Fintype.card (Equiv.Perm (Fin n)) : ENNReal)) ≠ ⊤ := by
    apply ENNReal.div_ne_top
    · exact ENNReal.natCast_ne_top _
    · exact_mod_cast (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨Equiv.refl (Fin n)⟩))
  refine (ENNReal.le_ofReal_iff_toReal_le ha_ne_top (by positivity)).2 ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  exact hfinal


private lemma zeroCount_eq_sum (k : ℕ → ℕ) (b : ℕ) :
    zeroCount k b = ∑ i ∈ Finset.range b, (if k i = 0 then (1 : ℕ) else 0) := by
  unfold zeroCount
  exact (Finset.sum_boole (fun i => k i = 0) (Finset.range b)).symm

private lemma zeroCount_mono (k : ℕ → ℕ) {a b : ℕ} (hab : a ≤ b) :
    zeroCount k a ≤ zeroCount k b := by
  unfold zeroCount
  refine Finset.card_le_card ?_
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 hab, hi.2⟩

private lemma finRotate_val_local {n : ℕ} (i : Fin n) :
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

private lemma finRotate_pow_val_local (n m : ℕ) (i : Fin n) :
    ((finRotate n ^ m) i : ℕ) = ((i : ℕ) + m) % n := by
  match n with
  | 0 => exact i.elim0
  | n + 1 =>
    induction m with
    | zero => simp [Nat.mod_eq_of_lt i.isLt]
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, finRotate_val_local, ih]
      rw [Nat.mod_add_mod, Nat.add_assoc]

private lemma rotatedWord_apply_of_lt {n : ℕ} (hn : 0 < n)
    (mfun : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) (x : Fin n → ℕ)
    (p : Equiv.Perm (Fin n)) {i : ℕ} (hi : i < n) :
    rotatedWord mfun (x, p) i =
      x (p ⟨(i + mfun x p) % n, Nat.mod_lt _ hn⟩) := by
  dsimp [rotatedWord, rotatePerm]
  have hinner : (finRotate n ^ mfun x p) ⟨i, hi⟩ =
      ⟨(i + mfun x p) % n, Nat.mod_lt _ hn⟩ :=
    Fin.ext (finRotate_pow_val_local n (mfun x p) ⟨i, hi⟩)
  have harr : arrangedWord x (p * finRotate n ^ mfun x p) i =
      x ((p * finRotate n ^ mfun x p) ⟨i, hi⟩) := by
    simp [arrangedWord, hi]
  rw [harr, Equiv.Perm.mul_apply, hinner]

private lemma zeroCount_rotatedWord_eq_sum {n : ℕ} (hn : 0 < n)
    (mfun : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) (x : Fin n → ℕ)
    (p : Equiv.Perm (Fin n)) {b : ℕ} (hb : b ≤ n) :
    zeroCount (rotatedWord mfun (x, p)) b =
      ∑ i ∈ Finset.range b,
        (if arrangedWord x p ((i + mfun x p) % n) = 0 then (1 : ℕ) else 0) := by
  classical
  rw [zeroCount_eq_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hib : i < b := Finset.mem_range.mp hi
  have hin : i < n := lt_of_lt_of_le hib hb
  rw [rotatedWord_apply_of_lt hn mfun x p hin]
  have hj : (i + mfun x p) % n < n := Nat.mod_lt _ hn
  have harr : arrangedWord x p ((i + mfun x p) % n) =
      x (p ⟨(i + mfun x p) % n, hj⟩) := by
    simp [arrangedWord, hj]
  rw [harr]

private lemma zeroCount_rotatedWord_eq_sub {n : ℕ} (hn : 0 < n)
    (mfun : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) (x : Fin n → ℕ)
    (p : Equiv.Perm (Fin n)) {b : ℕ} (hb : b ≤ n)
    (hle : mfun x p % n + b ≤ n) :
    zeroCount (rotatedWord mfun (x, p)) b =
      zeroCount (arrangedWord x p) (mfun x p % n + b) -
        zeroCount (arrangedWord x p) (mfun x p % n) := by
  classical
  let u : ℕ := mfun x p % n
  let f : ℕ → ℕ := fun j => if arrangedWord x p j = 0 then (1 : ℕ) else 0
  have hrot : zeroCount (rotatedWord mfun (x, p)) b =
      ∑ i ∈ Finset.range b, f (u + i) := by
    rw [zeroCount_rotatedWord_eq_sum hn mfun x p hb]
    apply Finset.sum_congr rfl
    intro i hi
    have hib : i < b := Finset.mem_range.mp hi
    have hin : i < n := lt_of_lt_of_le hib hb
    have hlt : u + i < n := by dsimp [u]; omega
    have hval : (i + mfun x p) % n = u + i := by
      have hq : (i + mfun x p) % n = (i + u) % n := by
        dsimp [u]
        rw [Nat.add_mod_mod]
      rw [hq, Nat.mod_eq_of_lt (by omega : i + u < n), Nat.add_comm i u]
    rw [hval]
  have hsum : zeroCount (arrangedWord x p) (u + b) =
      zeroCount (arrangedWord x p) u + zeroCount (rotatedWord mfun (x, p)) b := by
    rw [zeroCount_eq_sum, zeroCount_eq_sum, hrot]
    exact Finset.sum_range_add f u b
  dsimp [u] at hsum ⊢
  omega

private lemma zeroCount_rotatedWord_eq_add {n : ℕ} (hn : 0 < n)
    (mfun : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) (x : Fin n → ℕ)
    (p : Equiv.Perm (Fin n)) {b : ℕ} (hb : b ≤ n)
    (hgt : n < mfun x p % n + b) :
    zeroCount (rotatedWord mfun (x, p)) b =
      (zeroCount (arrangedWord x p) n - zeroCount (arrangedWord x p) (mfun x p % n)) +
        zeroCount (arrangedWord x p) (mfun x p % n + b - n) := by
  classical
  let u : ℕ := mfun x p % n
  let a : ℕ := n - u
  let c : ℕ := b - a
  let f : ℕ → ℕ := fun j => if arrangedWord x p j = 0 then (1 : ℕ) else 0
  have hu_lt : u < n := Nat.mod_lt _ hn
  have ha_lt_b : a < b := by dsimp [a]; omega
  have hbc : a + c = b := by dsimp [c]; omega
  have hc_eq : c = u + b - n := by dsimp [a, c]; omega
  have hrot : zeroCount (rotatedWord mfun (x, p)) b =
      ∑ i ∈ Finset.range b, f ((i + u) % n) := by
    rw [zeroCount_rotatedWord_eq_sum hn mfun x p hb]
    apply Finset.sum_congr rfl
    intro i hi
    have hib : i < b := Finset.mem_range.mp hi
    have hin : i < n := lt_of_lt_of_le hib hb
    have hval : (i + mfun x p) % n = (i + u) % n := by
      dsimp [u]
      rw [Nat.add_mod_mod]
    rw [hval]
  have hsplit : (∑ i ∈ Finset.range b, f ((i + u) % n)) =
      (∑ i ∈ Finset.range a, f ((i + u) % n)) +
        ∑ j ∈ Finset.range c, f (((a + j) + u) % n) := by
    rw [← hbc]
    exact Finset.sum_range_add (fun i => f ((i + u) % n)) a c
  have hs1 : (∑ i ∈ Finset.range a, f ((i + u) % n)) =
      ∑ i ∈ Finset.range a, f (u + i) := by
    apply Finset.sum_congr rfl
    intro i hi
    have hi_a : i < a := Finset.mem_range.mp hi
    have hiu : i + u < n := by dsimp [a] at hi_a; omega
    rw [Nat.mod_eq_of_lt hiu, Nat.add_comm i u]
  have hCn : zeroCount (arrangedWord x p) n =
      zeroCount (arrangedWord x p) u + ∑ i ∈ Finset.range a, f (u + i) := by
    have h1 := Finset.sum_range_add f u a
    have hua : u + a = n := by dsimp [a]; omega
    rw [hua] at h1
    rw [zeroCount_eq_sum, zeroCount_eq_sum]
    exact h1
  have hs2 : (∑ j ∈ Finset.range c, f (((a + j) + u) % n)) =
      ∑ j ∈ Finset.range c, f j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjc : j < c := Finset.mem_range.mp hj
    have ha_pos : 0 < a := by dsimp [a]; omega
    have hjn : j < n := by omega
    have hmod : ((a + j) + u) % n = j := by
      have hsum : (a + j) + u = n + j := by dsimp [a]; omega
      rw [hsum]
      simp [Nat.mod_eq_of_lt hjn]
    rw [hmod]
  have hCc : zeroCount (arrangedWord x p) c = ∑ j ∈ Finset.range c, f j :=
    zeroCount_eq_sum (arrangedWord x p) c
  rw [hrot, hsplit, hs1, hs2]
  have hsub : zeroCount (arrangedWord x p) n - zeroCount (arrangedWord x p) u =
      ∑ i ∈ Finset.range a, f (u + i) := by
    omega
  rw [← hc_eq, hsub, ← hCc]

private lemma abs_zeroCount_rotated_sub_le {n : ℕ} (hn : 0 < n)
    (mfun : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) (x : Fin n → ℕ)
    (p : Equiv.Perm (Fin n)) {b : ℕ} (hb : b ≤ n) {ε : ℝ}
    (hZpos : 0 < (rowZeroCount x : ℝ))
    (harr : ∀ t ≤ n, |(zeroCount (arrangedWord x p) t : ℝ) /
      (rowZeroCount x : ℝ) - (t : ℝ) / (n : ℝ)| ≤ ε / 2) :
    |(zeroCount (rotatedWord mfun (x, p)) b : ℝ) /
      (rowZeroCount x : ℝ) - (b : ℝ) / (n : ℝ)| ≤ ε := by
  classical
  let u : ℕ := mfun x p % n
  let Z : ℝ := (rowZeroCount x : ℝ)
  let C : ℕ → ℝ := fun t => (zeroCount (arrangedWord x p) t : ℝ)
  have hu : u < n := Nat.mod_lt _ hn
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hZne : Z ≠ 0 := ne_of_gt hZpos
  by_cases hle : u + b ≤ n
  · have hsub := zeroCount_rotatedWord_eq_sub hn mfun x p hb hle
    have hmono_u : zeroCount (arrangedWord x p) u ≤
        zeroCount (arrangedWord x p) (u + b) :=
      zeroCount_mono (arrangedWord x p) (Nat.le_add_right u b)
    have hadd : zeroCount (arrangedWord x p) (u + b) =
        zeroCount (arrangedWord x p) u + zeroCount (rotatedWord mfun (x, p)) b := by
      dsimp [u] at hsub hmono_u ⊢
      omega
    have hCub : C (u + b) = C u + (zeroCount (rotatedWord mfun (x, p)) b : ℝ) := by
      dsimp [C]
      exact_mod_cast hadd
    have hdecomp : (zeroCount (rotatedWord mfun (x, p)) b : ℝ) / Z - (b : ℝ) / n =
        (C (u + b) / Z - ((u + b : ℕ) : ℝ) / n) - (C u / Z - (u : ℝ) / n) := by
      rw [hCub]
      dsimp [Z, C, u] at *
      push_cast
      field_simp [hnR, hZne]
      ring_nf
    rw [hdecomp]
    have h1 := harr (u + b) hle
    have h2 := harr u (le_of_lt hu)
    have htri : |(C (u + b) / Z - ((u + b : ℕ) : ℝ) / n) - (C u / Z - (u : ℝ) / n)| ≤
        |C (u + b) / Z - ((u + b : ℕ) : ℝ) / n| + |C u / Z - (u : ℝ) / n| := by
      have h := abs_add_le (C (u + b) / Z - ((u + b : ℕ) : ℝ) / n)
        (-(C u / Z - (u : ℝ) / n))
      calc |(C (u + b) / Z - ((u + b : ℕ) : ℝ) / n) - (C u / Z - (u : ℝ) / n)|
          = |(C (u + b) / Z - ((u + b : ℕ) : ℝ) / n) +
              (-(C u / Z - (u : ℝ) / n))| := by ring_nf
        _ ≤ |C (u + b) / Z - ((u + b : ℕ) : ℝ) / n| +
              |-(C u / Z - (u : ℝ) / n)| := h
        _ = |C (u + b) / Z - ((u + b : ℕ) : ℝ) / n| +
              |C u / Z - (u : ℝ) / n| := by rw [abs_neg]
    linarith
  · have hgt : n < u + b := by omega
    have hadd := zeroCount_rotatedWord_eq_add hn mfun x p hb hgt
    have hnu : zeroCount (arrangedWord x p) u ≤ zeroCount (arrangedWord x p) n :=
      zeroCount_mono _ (le_of_lt hu)
    have hreld : (zeroCount (rotatedWord mfun (x, p)) b : ℝ) =
        Z - C u + C (u + b - n) := by
      dsimp [u, C] at hadd ⊢
      rw [hadd, Nat.cast_add, Nat.cast_sub hnu]
      have hCn : (zeroCount (arrangedWord x p) n : ℝ) = Z := by
        dsimp [Z]
        exact_mod_cast zeroCount_arrangedWord_eq n x p
      rw [hCn]
    let c : ℕ := u + b - n
    have hc_lt_n : c < n := by dsimp [c]; omega
    have hbR : (b : ℝ) = (n : ℝ) - (u : ℝ) + (c : ℝ) := by
      have hnat : n - u + c = b := by dsimp [c]; omega
      have hu_le : u ≤ n := le_of_lt hu
      calc (b : ℝ) = ((n - u + c : ℕ) : ℝ) := by rw [hnat]
        _ = ((n - u : ℕ) : ℝ) + (c : ℝ) := by push_cast; rfl
        _ = (n : ℝ) - (u : ℝ) + (c : ℝ) := by rw [Nat.cast_sub hu_le]
    have hdecomp : (zeroCount (rotatedWord mfun (x, p)) b : ℝ) / Z - (b : ℝ) / n =
        -(C u / Z - (u : ℝ) / n) + (C c / Z - (c : ℝ) / n) := by
      rw [hreld, hbR]
      dsimp [Z, C, c] at *
      field_simp [hnR, hZne]
      ring_nf
    rw [hdecomp]
    have h1 := harr u (le_of_lt hu)
    have h2 := harr c (le_of_lt hc_lt_n)
    have htri : |-(C u / Z - (u : ℝ) / n) + (C c / Z - (c : ℝ) / n)| ≤
        |C u / Z - (u : ℝ) / n| + |C c / Z - (c : ℝ) / n| := by
      have h := abs_add_le (-(C u / Z - (u : ℝ) / n)) (C c / Z - (c : ℝ) / n)
      have hneg : |-(C u / Z - (u : ℝ) / n)| = |C u / Z - (u : ℝ) / n| := abs_neg _
      linarith
    linarith

private lemma exists_grid_bracket {n M b : ℕ} (hn : 0 < n) (hM : 0 < M) (hb : b ≤ n) :
    ∃ i < M, (i * n) / M ≤ b ∧ b ≤ ((i + 1) * n) / M := by
  classical
  let q : ℕ := (b * M) / n
  let i : ℕ := min (M - 1) q
  have hiM : i < M := by
    have : i ≤ M - 1 := min_le_left _ _
    omega
  refine ⟨i, hiM, ?_, ?_⟩
  · have hiq : i ≤ q := min_le_right _ _
    have h1 : i * n ≤ q * n := Nat.mul_le_mul_right n hiq
    have h2 : q * n ≤ b * M := Nat.div_mul_le_self (b * M) n
    have h3 : (i * n) / M ≤ (b * M) / M := Nat.div_le_div_right (le_trans h1 h2)
    have h4 : (b * M) / M = b := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_right b hM
    rwa [h4] at h3
  · have hle : b * M ≤ (i + 1) * n := by
      by_cases hq : q ≤ M - 1
      · have hiq : i = q := min_eq_right hq
        rw [hiq]
        have hlt := Nat.lt_div_mul_add (a := b * M) hn
        have hle' : b * M ≤ (b * M) / n * n + n := hlt.le
        have hcalc : (b * M) / n * n + n = ((b * M) / n + 1) * n := by ring
        rwa [hcalc] at hle'
      · have hq' : M - 1 < q := by omega
        have hi : i = M - 1 := min_eq_left hq'.le
        rw [hi]
        have h1 : b * M ≤ n * M := Nat.mul_le_mul_right M hb
        rw [Nat.mul_comm n M] at h1
        have hM1 : M - 1 + 1 = M := Nat.sub_add_cancel hM
        rw [hM1]
        exact h1
    have hdiv := Nat.div_le_div_right hle (c := M)
    have h4 : (b * M) / M = b := by
      rw [Nat.mul_comm]
      exact Nat.mul_div_right b hM
    rwa [h4] at hdiv

private lemma grid_step_le {n M i : ℕ} (_hn : 0 < n) (_hM : 0 < M) :
    ((((i + 1) * n) / M : ℕ) : ℝ) - (((i * n) / M : ℕ) : ℝ) ≤ (n : ℝ) / M + 1 := by
  have hle : ((i + 1) * n) / M ≤ (i * n) / M + n / M + 1 := by
    have h := Nat.add_div_le_div_add_div_add_one (i * n) n M
    have heq : (i + 1) * n = i * n + n := by ring
    rwa [heq]
  have hcast : ((((i + 1) * n) / M : ℕ) : ℝ) ≤
      (((i * n) / M : ℕ) : ℝ) + ((n / M : ℕ) : ℝ) + 1 := by exact_mod_cast hle
  have hdivle : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / M := Nat.cast_div_le
  linarith

private lemma grid_interpolation_bound {n M b : ℕ} {ε : ℝ} (hn : 0 < n) (hM : 0 < M)
    {x : Fin n → ℕ} {p : Equiv.Perm (Fin n)} (hb : b ≤ n)
    (hZpos : 0 < (rowZeroCount x : ℝ))
    (hMeps : 1 / (M : ℝ) < ε / 8) (hneps : 1 / (n : ℝ) ≤ ε / 8)
    (hgrid : ∀ i ≤ M,
      |permPrefix x p ((i * n) / M) / (rowZeroCount x : ℝ) -
        (((i * n) / M : ℕ) : ℝ) / n| ≤ ε / 4) :
    |permPrefix x p b / (rowZeroCount x : ℝ) - (b : ℝ) / n| ≤ ε / 2 := by
  classical
  obtain ⟨i, hiM, hb0, hb1⟩ := exists_grid_bracket hn hM hb
  let t0 : ℕ := (i * n) / M
  let t1 : ℕ := ((i + 1) * n) / M
  let Z : ℝ := (rowZeroCount x : ℝ)
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have h0 : t0 ≤ b := hb0
  have h1 : b ≤ t1 := hb1
  have hmono0 : permPrefix x p t0 ≤ permPrefix x p b := permPrefix_mono x p h0
  have hmono1 : permPrefix x p b ≤ permPrefix x p t1 := permPrefix_mono x p h1
  have hr0 : permPrefix x p t0 / Z ≤ permPrefix x p b / Z :=
    div_le_div_of_nonneg_right hmono0 hZpos.le
  have hr1 : permPrefix x p b / Z ≤ permPrefix x p t1 / Z :=
    div_le_div_of_nonneg_right hmono1 hZpos.le
  have he0 : (t0 : ℝ) / n ≤ (b : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast h0) hnR.le
  have he1 : (b : ℝ) / n ≤ (t1 : ℝ) / n :=
    div_le_div_of_nonneg_right (by exact_mod_cast h1) hnR.le
  have ht0 := hgrid i (le_of_lt hiM)
  have ht1 := hgrid (i + 1) (Nat.succ_le_of_lt hiM)
  have hdelta : ((t1 : ℝ) - (t0 : ℝ)) / n ≤ ε / 4 := by
    have hstep := grid_step_le (i := i) hn hM
    have hle' : (t1 : ℝ) - (t0 : ℝ) ≤ (n : ℝ) / M + 1 := hstep
    have hdivle' : ((t1 : ℝ) - (t0 : ℝ)) / n ≤ ((n : ℝ) / M + 1) / n :=
      div_le_div_of_nonneg_right hle' hnR.le
    have heq : ((n : ℝ) / M + 1) / n = 1 / (M : ℝ) + 1 / (n : ℝ) := by
      field_simp [hnR.ne']
    rw [heq] at hdivle'
    linarith
  have hdelta_le : (t1 : ℝ) / n - (t0 : ℝ) / n ≤ ε / 4 := by
    have : (t1 : ℝ) / n - (t0 : ℝ) / n = ((t1 : ℝ) - (t0 : ℝ)) / n := by ring
    rwa [this]
  by_cases hcase : permPrefix x p b / Z ≤ (b : ℝ) / n
  · have hle : (b : ℝ) / n - permPrefix x p b / Z ≤
        (t1 : ℝ) / n - permPrefix x p t0 / Z := by linarith
    have hdecomp : (t1 : ℝ) / n - permPrefix x p t0 / Z =
        ((t1 : ℝ) / n - (t0 : ℝ) / n) +
          ((t0 : ℝ) / n - permPrefix x p t0 / Z) := by ring
    have hterm : (t0 : ℝ) / n - permPrefix x p t0 / Z ≤ ε / 4 := by
      calc (t0 : ℝ) / n - permPrefix x p t0 / Z
          ≤ |(t0 : ℝ) / n - permPrefix x p t0 / Z| := le_abs_self _
        _ = |permPrefix x p t0 / Z - (t0 : ℝ) / n| := abs_sub_comm _ _
        _ ≤ ε / 4 := ht0
    have habs : |permPrefix x p b / Z - (b : ℝ) / n| =
        (b : ℝ) / n - permPrefix x p b / Z := by
      rw [abs_of_nonpos (by linarith)]
      ring
    rw [habs]
    have hsum : (t1 : ℝ) / n - permPrefix x p t0 / Z ≤ ε / 4 + ε / 4 := by
      rw [hdecomp]
      linarith
    linarith
  · have hlt : (b : ℝ) / n < permPrefix x p b / Z := lt_of_not_ge hcase
    have hle : permPrefix x p b / Z - (b : ℝ) / n ≤
        permPrefix x p t1 / Z - (t0 : ℝ) / n := by linarith
    have hdecomp : permPrefix x p t1 / Z - (t0 : ℝ) / n =
        (permPrefix x p t1 / Z - (t1 : ℝ) / n) +
          ((t1 : ℝ) / n - (t0 : ℝ) / n) := by ring
    have hterm : permPrefix x p t1 / Z - (t1 : ℝ) / n ≤ ε / 4 := by
      calc permPrefix x p t1 / Z - (t1 : ℝ) / n
          ≤ |permPrefix x p t1 / Z - (t1 : ℝ) / n| := le_abs_self _
        _ ≤ ε / 4 := ht1
    have habs : |permPrefix x p b / Z - (b : ℝ) / n| =
        permPrefix x p b / Z - (b : ℝ) / n := abs_of_nonneg (by linarith)
    rw [habs]
    have hsum : permPrefix x p t1 / Z - (t0 : ℝ) / n ≤ ε / 4 + ε / 4 := by
      rw [hdecomp]
      linarith
    linarith

private lemma grid_error_measure_le {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℕ)
    {b : ℕ} (hb : b ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hZpos : 0 < (rowZeroCount x : ℝ)) :
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | ε / 4 < |permPrefix x p b / (rowZeroCount x : ℝ) - (b : ℝ) / n|} ≤
    ENNReal.ofReal (16 / (ε ^ 2 * (rowZeroCount x : ℝ))) := by
  let Z : ℝ := (rowZeroCount x : ℝ)
  let τ : ℝ := (ε / 4) * Z
  have hτpos : 0 < τ := by dsimp [τ]; positivity
  have hZne : Z ≠ 0 := ne_of_gt hZpos
  have hiff : {p : Equiv.Perm (Fin n) |
      τ < |permPrefix x p b - (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))|} =
      {p : Equiv.Perm (Fin n) |
        ε / 4 < |permPrefix x p b / (rowZeroCount x : ℝ) - (b : ℝ) / n|} := by
    ext p
    simp only [Set.mem_ofPred_eq]
    have hrew : permPrefix x p b / (rowZeroCount x : ℝ) - (b : ℝ) / n =
        (permPrefix x p b - (b : ℝ) * ((rowZeroCount x : ℝ) / (n : ℝ))) /
          (rowZeroCount x : ℝ) := by
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      dsimp [Z] at hZne
      field_simp [hnR, hZne]
    rw [hrew, abs_div, abs_of_pos hZpos, lt_div_iff₀ hZpos]
  rw [← hiff]
  have hmeas := measure_permPrefix_dev_le hn x hb hτpos
  refine hmeas.trans_eq ?_
  congr 1
  dsimp [τ, Z]
  field_simp [hZne, hε.ne']
  ring

private lemma uniformOn_perm_rotated_bad_le {n : ℕ} (hn2 : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (hnε : (8 : ℝ) ≤ ε * (n : ℝ)) (x : Fin n → ℕ)
    (hZpos : 0 < (rowZeroCount x : ℝ))
    (mfun : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) :
    uniformOn (univ : Set (Equiv.Perm (Fin n)))
      {p | ∃ b ≤ n, ε < |(zeroCount (rotatedWord mfun (x, p)) b : ℝ) /
        (rowZeroCount x : ℝ) - (b : ℝ) / (n : ℝ)|} ≤
    ENNReal.ofReal (((((⌈8 / ε⌉₊ + 1) + 1 : ℕ)) : ℝ) * 16 /
      (ε ^ 2 * (rowZeroCount x : ℝ))) := by
  classical
  have hn0 : 0 < n := by omega
  let M : ℕ := ⌈8 / ε⌉₊ + 1
  have hMposNat : 0 < M := by dsimp [M]; omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMposNat
  have hε8 : (0 : ℝ) < ε / 8 := by positivity
  have hMeps : 1 / (M : ℝ) < ε / 8 := by
    have hceil : (8 : ℝ) / ε ≤ (⌈8 / ε⌉₊ : ℝ) := Nat.le_ceil (8 / ε)
    have hlt : (8 : ℝ) / ε < (M : ℝ) := by
      dsimp [M]
      push_cast
      linarith
    have hmul : (8 : ℝ) < ε * (M : ℝ) := by
      have := (div_lt_iff₀ hε).mp hlt
      linarith
    rw [div_lt_iff₀ hMpos]
    linarith
  have hne : 1 / (n : ℝ) ≤ ε / 8 := by
    have hn0R : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_le_iff₀ hn0R]
    linarith
  let gridBad : Set (Equiv.Perm (Fin n)) :=
    {p | ∃ i ∈ Finset.range (M + 1),
      ε / 4 < |permPrefix x p ((i * n) / M) / (rowZeroCount x : ℝ) -
        (((i * n) / M : ℕ) : ℝ) / (n : ℝ)|}
  have hsubset : {p : Equiv.Perm (Fin n) | ∃ b ≤ n,
      ε < |(zeroCount (rotatedWord mfun (x, p)) b : ℝ) /
        (rowZeroCount x : ℝ) - (b : ℝ) / (n : ℝ)|} ⊆ gridBad := by
    intro p hp
    by_contra hnot
    have hgrid : ∀ i ≤ M,
        |permPrefix x p ((i * n) / M) / (rowZeroCount x : ℝ) -
          (((i * n) / M : ℕ) : ℝ) / (n : ℝ)| ≤ ε / 4 := by
      intro i hi
      by_contra hgt
      apply hnot
      refine ⟨i, ?_, lt_of_not_ge hgt⟩
      simp only [Finset.mem_range]
      omega
    obtain ⟨b, hb, hbad⟩ := hp
    have harr : ∀ t ≤ n, |(zeroCount (arrangedWord x p) t : ℝ) /
        (rowZeroCount x : ℝ) - (t : ℝ) / (n : ℝ)| ≤ ε / 2 := by
      intro t ht
      have hper : permPrefix x p t = (zeroCount (arrangedWord x p) t : ℝ) :=
        permPrefix_eq_zeroCount ht
      rw [← hper]
      exact grid_interpolation_bound hn0 hMposNat ht hZpos hMeps hne hgrid
    have hrot := abs_zeroCount_rotated_sub_le hn0 mfun x p hb hZpos harr
    exact not_lt_of_ge hrot hbad
  have hgrid_meas : uniformOn (univ : Set (Equiv.Perm (Fin n))) gridBad ≤
      ENNReal.ofReal (((M + 1 : ℕ) : ℝ) * 16 / (ε ^ 2 * (rowZeroCount x : ℝ))) := by
    have hset : gridBad = ⋃ i ∈ Finset.range (M + 1),
        {p : Equiv.Perm (Fin n) |
          ε / 4 < |permPrefix x p ((i * n) / M) / (rowZeroCount x : ℝ) -
            (((i * n) / M : ℕ) : ℝ) / (n : ℝ)|} := by
      ext p
      simp [gridBad]
    rw [hset]
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (M + 1),
        uniformOn (univ : Set (Equiv.Perm (Fin n)))
          {p : Equiv.Perm (Fin n) |
            ε / 4 < |permPrefix x p ((i * n) / M) / (rowZeroCount x : ℝ) -
              (((i * n) / M : ℕ) : ℝ) / (n : ℝ)|} ≤
        ENNReal.ofReal (16 / (ε ^ 2 * (rowZeroCount x : ℝ))) := by
      intro i hi
      have hib : i ≤ M := by
        have := Finset.mem_range.mp hi
        omega
      have hb_i : (i * n) / M ≤ n := by
        have h1 : i * n ≤ M * n := Nat.mul_le_mul_right n hib
        have h2 : (i * n) / M ≤ (M * n) / M := Nat.div_le_div_right h1
        have h3 : (M * n) / M = n := Nat.mul_div_right n hMposNat
        rwa [h3] at h2
      exact grid_error_measure_le hn2 x hb_i hε hZpos
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range]
    rw [← ENNReal.ofReal_natCast (M + 1), ← ENNReal.ofReal_mul (by positivity)]
    ring_nf
    exact le_rfl
  exact (measure_mono hsubset).trans hgrid_meas


private lemma arrangedLaw_apply_lintegral {n : ℕ} (μ : Measure (Fin n → ℕ))
    (S : Set ((Fin n → ℕ) × Equiv.Perm (Fin n))) :
    arrangedLaw μ S = ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin n)))
      (Prod.mk x ⁻¹' S) ∂μ := by
  rw [arrangedLaw, Measure.prod_apply (MeasurableSet.of_discrete)]

private lemma zeroCount_rotatedWord_full {n : ℕ}
    (mfun : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) (x : Fin n → ℕ)
    (p : Equiv.Perm (Fin n)) :
    zeroCount (rotatedWord mfun (x, p)) n = rowZeroCount x := by
  dsimp [rotatedWord]
  exact zeroCount_arrangedWord_eq n x (rotatePerm p (mfun x p))

private lemma arrangedLaw_rotated_bad_gt_le
    {N : ℕ → ℕ} {ν : ∀ j, Measure (Fin (N j) → ℕ)}
    [∀ j, IsProbabilityMeasure (ν j)] [∀ j, IsProbabilityMeasure (arrangedLaw (ν j))]
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ)
    {ε η : ℝ} (hε : 0 < ε) (_hη : 0 < η) (K' : ℕ)
    (hK'2 : 2 ≤ K')
    (hKeps : (8 : ℝ) ≤ ε * (K' : ℝ))
    (hCepsK' : (((⌈8 / ε⌉₊ + 1) + 1 : ℕ) : ℝ) * 16 / ε ^ 2 / (K' : ℝ) ≤ η / 2) :
    ∀ j, arrangedLaw (ν j)
      {ω | K' < rowZeroCount ω.1 ∧
        ∃ b ≤ N j, ε < |(zeroCount (rotatedWord (m j) ω) b : ℝ) /
          (rowZeroCount ω.1 : ℝ) - (b : ℝ) / (N j : ℝ)|} ≤
      ENNReal.ofReal (η / 2) := by
  intro j
  classical
  let B : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
    {ω | K' < rowZeroCount ω.1 ∧
      ∃ b ≤ N j, ε < |(zeroCount (rotatedWord (m j) ω) b : ℝ) /
        (rowZeroCount ω.1 : ℝ) - (b : ℝ) / (N j : ℝ)|}
  change arrangedLaw (ν j) B ≤ ENNReal.ofReal (η / 2)
  rw [arrangedLaw_apply_lintegral]
  have hpoint : ∀ x : Fin (N j) → ℕ,
      uniformOn (univ : Set (Equiv.Perm (Fin (N j)))) (Prod.mk x ⁻¹' B) ≤
        ENNReal.ofReal (η / 2) := by
    intro x
    by_cases hZgt : K' < rowZeroCount x
    · have hZleN : rowZeroCount x ≤ N j := rowZeroCount_le (N j) x
      have hn2 : 2 ≤ N j := by omega
      have hZpos : 0 < (rowZeroCount x : ℝ) := by
        have : 0 < rowZeroCount x := by omega
        exact_mod_cast this
      have hKN : (K' : ℝ) < (N j : ℝ) := by
        have : K' < N j := lt_of_lt_of_le hZgt hZleN
        exact_mod_cast this
      have hnε : (8 : ℝ) ≤ ε * (N j : ℝ) := by nlinarith [hKeps, hKN, hε]
      have hpre : Prod.mk x ⁻¹' B =
          {p : Equiv.Perm (Fin (N j)) | ∃ b ≤ N j,
            ε < |(zeroCount (rotatedWord (m j) (x, p)) b : ℝ) /
              (rowZeroCount x : ℝ) - (b : ℝ) / (N j : ℝ)|} := by
        ext p
        simp [B, hZgt]
      rw [hpre]
      have hbound := uniformOn_perm_rotated_bad_le hn2 hε hnε x hZpos (m j)
      have hCeq : ((((⌈8 / ε⌉₊ + 1) + 1 : ℕ) : ℝ) * 16 /
          (ε ^ 2 * (rowZeroCount x : ℝ))) =
          ((((⌈8 / ε⌉₊ + 1) + 1 : ℕ) : ℝ) * 16 / ε ^ 2) /
            (rowZeroCount x : ℝ) := by
        have hZne : (rowZeroCount x : ℝ) ≠ 0 := ne_of_gt hZpos
        have hεne : ε ≠ 0 := ne_of_gt hε
        field_simp [hZne, hεne]
      have hCeps_nonneg :
          0 ≤ (((⌈8 / ε⌉₊ + 1) + 1 : ℕ) : ℝ) * 16 / ε ^ 2 := by positivity
      have hK'pos : (0 : ℝ) < (K' : ℝ) := by
        have : 0 < K' := by omega
        exact_mod_cast this
      have hZgt' : (K' : ℝ) < (rowZeroCount x : ℝ) := by exact_mod_cast hZgt
      have hboundx : ((((⌈8 / ε⌉₊ + 1) + 1 : ℕ) : ℝ) * 16 / ε ^ 2) /
          (rowZeroCount x : ℝ) ≤ η / 2 := by
        have h1 : ((((⌈8 / ε⌉₊ + 1) + 1 : ℕ) : ℝ) * 16 / ε ^ 2) /
            (rowZeroCount x : ℝ) ≤
            ((((⌈8 / ε⌉₊ + 1) + 1 : ℕ) : ℝ) * 16 / ε ^ 2) / (K' : ℝ) :=
          div_le_div_of_nonneg_left hCeps_nonneg hK'pos hZgt'.le
        exact le_trans h1 hCepsK'
      calc
        uniformOn (univ : Set (Equiv.Perm (Fin (N j))))
            {p : Equiv.Perm (Fin (N j)) | ∃ b ≤ N j,
              ε < |(zeroCount (rotatedWord (m j) (x, p)) b : ℝ) /
                (rowZeroCount x : ℝ) - (b : ℝ) / (N j : ℝ)|}
            ≤ ENNReal.ofReal ((((⌈8 / ε⌉₊ + 1) + 1 : ℕ) : ℝ) * 16 /
                (ε ^ 2 * (rowZeroCount x : ℝ))) := hbound
        _ = ENNReal.ofReal ((((⌈8 / ε⌉₊ + 1) + 1 : ℕ) : ℝ) * 16 / ε ^ 2 /
              (rowZeroCount x : ℝ)) := by rw [hCeq]
        _ ≤ ENNReal.ofReal (η / 2) := ENNReal.ofReal_le_ofReal hboundx
    · have hempty : Prod.mk x ⁻¹' B = ∅ := by
        ext p
        simp [B, hZgt]
      rw [hempty]
      simp
  calc
    ∫⁻ x, uniformOn (univ : Set (Equiv.Perm (Fin (N j)))) (Prod.mk x ⁻¹' B) ∂ν j
        ≤ ∫⁻ x, ENNReal.ofReal (η / 2) ∂ν j := lintegral_mono hpoint
    _ = ENNReal.ofReal (η / 2) := by
          rw [lintegral_const, measure_univ, mul_one]

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]
  [∀ j, IsProbabilityMeasure (arrangedLaw (ν j))]

/-- If the rescaled paths of random words, arranged uniformly, converge in law to a path that is not zero, then
the number of zeros of the words tends to infinity in probability, and the proportion of the zeros before each
position is uniformly close to the proportion of the positions, also after a rotation. -/
theorem eventually_measure_zeroCount_le (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ f ∂Q, ∃ t, f t ≠ 0)
    (hpath : TendstoInDistribution (fun j ω => arrangedPath (r j) ω) atTop (fun f => f)
      (fun j => arrangedLaw (ν j)) Q)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) (K : ℕ) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ j in atTop, arrangedLaw (ν j) {ω | zeroCount (rotatedWord (m j) ω) (N j) ≤ K ∨
      ∃ b ≤ N j, ε < |(zeroCount (rotatedWord (m j) ω) b : ℝ) / zeroCount (rotatedWord (m j) ω) (N j) -
        b / N j|} ≤ ENNReal.ofReal η := by
  classical
  let M : ℕ := ⌈8 / ε⌉₊ + 1
  let Ceps : ℝ := ((M + 1 : ℕ) : ℝ) * 16 / ε ^ 2
  let B : ℕ := ⌈2 * Ceps / η⌉₊ + 1
  let K' : ℕ := max K (max (M + 1) B)
  have hK'geK : K ≤ K' := by
    dsimp [K']
    exact le_max_left _ _
  have hKM1 : M + 1 ≤ K' := by
    dsimp [K']
    exact le_trans (le_max_left (M + 1) B) (le_max_right K (max (M + 1) B))
  have hK'ge2 : 2 ≤ K' := by
    have : 2 ≤ M + 1 := by dsimp [M]; omega
    exact le_trans this hKM1
  have hK'posNat : 0 < K' := by omega
  have hK'pos : (0 : ℝ) < (K' : ℝ) := by exact_mod_cast hK'posNat
  have hM_gt : (8 : ℝ) / ε < (M : ℝ) := by
    have hceil : (8 : ℝ) / ε ≤ (⌈8 / ε⌉₊ : ℝ) := Nat.le_ceil (8 / ε)
    dsimp [M]
    push_cast
    linarith
  have hKM_gt : (M : ℝ) < (K' : ℝ) := by
    have : (M : ℝ) + 1 ≤ (K' : ℝ) := by exact_mod_cast hKM1
    linarith
  have hK8 : (8 : ℝ) / ε < (K' : ℝ) := lt_trans hM_gt hKM_gt
  have hKeps : (8 : ℝ) ≤ ε * (K' : ℝ) := by
    have hm := mul_lt_mul_of_pos_left hK8 hε
    have hcancel : ((8 : ℝ) / ε) * ε = 8 := by field_simp [hε.ne']
    nlinarith
  have hCeps_nonneg :
      0 ≤ (((⌈8 / ε⌉₊ + 1) + 1 : ℕ) : ℝ) * 16 / ε ^ 2 := by positivity
  have hB_lt : 2 * Ceps / η < (B : ℝ) := by
    have hle : 2 * Ceps / η ≤ (⌈2 * Ceps / η⌉₊ : ℝ) := Nat.le_ceil (2 * Ceps / η)
    have hlt : (⌈2 * Ceps / η⌉₊ : ℝ) < (B : ℝ) := by
      dsimp [B]
      push_cast
      linarith
    linarith
  have hB_le_K' : B ≤ K' := by
    dsimp [K']
    exact le_trans (le_max_right (M + 1) B) (le_max_right K (max (M + 1) B))
  have htwoCeps_lt : 2 * Ceps / η < (K' : ℝ) :=
    lt_of_lt_of_le hB_lt (by exact_mod_cast hB_le_K')
  have hCepsK' : Ceps / (K' : ℝ) ≤ η / 2 := by
    have hmul : 2 * Ceps < (K' : ℝ) * η := (div_lt_iff₀ hη).mp htwoCeps_lt
    rw [div_le_iff₀ hK'pos]
    nlinarith
  have hCepsK'' : (((⌈8 / ε⌉₊ + 1) + 1 : ℕ) : ℝ) * 16 / ε ^ 2 / (K' : ℝ) ≤ η / 2 := by
    simpa [Ceps, M] using hCepsK'
  have hZle := eventually_measure_zeroCount_le_of_tendstoInDistribution
    (N := N) (r := r) (ν := ν) hr hsum hQ hpath K' (half_pos hη)
  have hBbound := arrangedLaw_rotated_bad_gt_le (N := N) (ν := ν) m hε hη K'
    hK'ge2 hKeps hCepsK''
  filter_upwards [hZle] with j hjZ
  let E : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
    {ω | zeroCount (rotatedWord (m j) ω) (N j) ≤ K ∨
      ∃ b ≤ N j, ε < |(zeroCount (rotatedWord (m j) ω) b : ℝ) /
        (zeroCount (rotatedWord (m j) ω) (N j) : ℝ) - (b : ℝ) / (N j : ℝ)|}
  let A : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
    {ω | zeroCount (arrangedWord ω.1 ω.2) (N j) ≤ K'}
  let B : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
    {ω | K' < rowZeroCount ω.1 ∧
      ∃ b ≤ N j, ε < |(zeroCount (rotatedWord (m j) ω) b : ℝ) /
        (rowZeroCount ω.1 : ℝ) - (b : ℝ) / (N j : ℝ)|}
  have hEsub : E ⊆ A ∪ B := by
    intro ω hω
    have hrot_eq : zeroCount (rotatedWord (m j) ω) (N j) = rowZeroCount ω.1 :=
      zeroCount_rotatedWord_full (m j) ω.1 ω.2
    have harr_eq : zeroCount (arrangedWord ω.1 ω.2) (N j) = rowZeroCount ω.1 :=
      zeroCount_arrangedWord_eq (N j) ω.1 ω.2
    dsimp [E] at hω
    rw [hrot_eq] at hω
    by_cases hZle' : rowZeroCount ω.1 ≤ K'
    · left
      simpa [A, harr_eq] using hZle'
    · right
      have hZgt : K' < rowZeroCount ω.1 := lt_of_not_ge hZle'
      refine ⟨hZgt, ?_⟩
      rcases hω with hK | hBrot
      · exact absurd hK (fun h => hZle' (le_trans h hK'geK))
      · exact hBrot
  calc
    arrangedLaw (ν j) E
        ≤ arrangedLaw (ν j) (A ∪ B) := measure_mono hEsub
    _ ≤ arrangedLaw (ν j) A + arrangedLaw (ν j) B := measure_union_le _ _
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := by
          apply add_le_add
          · simpa [A] using hjZ
          · exact hBbound j
    _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
          congr 1
          ring

end LevyMaps
