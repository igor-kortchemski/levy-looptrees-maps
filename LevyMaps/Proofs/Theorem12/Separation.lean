module

public import LevyMaps.Proofs.Theorem12.RegularExcursion
public import LevyMaps.Proofs.Theorem12.SeparatingPair
public import LevyMaps.Proofs.Theorem12.WordPath
public import BGW.Skorokhod.Basic
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Order.Cadlag

/-!
# The separation property passes to the limit
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology BGW.Skorokhod
open scoped unitInterval Classical

private theorem wordWalk_zero_eq (k : ℕ → ℕ) : wordWalk k 0 = 0 := by
  simp [wordWalk]

private theorem wordWalk_succ_eq (k : ℕ → ℕ) (i : ℕ) :
    wordWalk k (i + 1) = wordWalk k i + ((k i : ℤ) - 1) := by
  rw [wordWalk, wordWalk, Finset.sum_range_succ]

private theorem wordWalk_step_ge (k : ℕ → ℕ) (i : ℕ) :
    wordWalk k i - 1 ≤ wordWalk k (i + 1) := by
  rw [wordWalk_succ_eq]
  have : (0 : ℤ) ≤ (k i : ℤ) := by positivity
  linarith

/-- The positions `i` and `j` give the same vertex of the map: the walk takes at both its minimum in between. -/
def SameLeaf (w : ℕ → ℤ) (i j : ℕ) : Prop :=
  w i = w j ∧ ∀ l, min i j ≤ l → l ≤ max i j → w i ≤ w l

/-- Among the positions before `N`, a vertex that occurs inside and outside `[p,q]` is that of `p` or `q`. -/
def ClosedInterval (w : ℕ → ℤ) (N p q : ℕ) : Prop :=
  ∀ i j, p ≤ i → i ≤ q → j < N → (j < p ∨ q < j) → SameLeaf w i j → SameLeaf w i p ∨ SameLeaf w i q

/-- An interval at whose ends the walk takes its minimum is closed. -/
theorem closedInterval_of_min {w : ℕ → ℤ} {N p q : ℕ} (hpq : p ≤ q) (h : w p = w q)
    (hmin : ∀ l, p ≤ l → l ≤ q → w p ≤ w l) : ClosedInterval w N p q := by
  have _ := hpq
  intro i j hpi hiq _ hjout hs
  rcases hs with ⟨hij, hle⟩
  rcases hjout with hjp | hqj
  · left
    have hle_p : w i ≤ w p := hle p (by omega) (by omega)
    have hwp_i : w p ≤ w i := hmin i hpi hiq
    have hwi : w i = w p := le_antisymm hle_p hwp_i
    refine ⟨hwi, ?_⟩
    rw [min_eq_right hpi, max_eq_left hpi]
    intro l hpl hli
    rw [hwi]
    exact hmin l hpl (le_trans hli hiq)
  · right
    have hle_q : w i ≤ w q := hle q (by omega) (by omega)
    have hwq_i : w q ≤ w i := by
      have := hmin i hpi hiq
      rwa [h] at this
    have hwi : w i = w q := le_antisymm hle_q hwq_i
    refine ⟨hwi, ?_⟩
    rw [min_eq_left hiq, max_eq_right hiq]
    intro l hil hlq
    rw [hwi]
    have hle' : w p ≤ w l := hmin l (le_trans hpi hil) hlq
    simpa [← h] using hle'

/-- The interval between the first visits, after a time `m`, of two levels at least `w m`, is closed. -/
theorem closedInterval_of_descents {w : ℕ → ℤ} {N m p q : ℕ} (hmp : m < p) (hpq : p ≤ q) (hm : w m ≤ w q)
    (hp : ∀ l, m < l → l < p → w p < w l) (hq : ∀ l, m < l → l < q → w q < w l) : ClosedInterval w N p q := by
  have _ := hpq
  intro i j hpi hiq _ hjout hs
  rcases hs with ⟨hij, hle⟩
  have hmp_i : m < i := lt_of_lt_of_le hmp hpi
  rcases hjout with hjp | hqj
  · by_cases hjm : m < j
    · have hwp_j : w p < w j := hp j hjm hjp
      have hle_p : w i ≤ w p := hle p (by omega) (by omega)
      have : w i < w i := by
        calc w i ≤ w p := hle_p
          _ < w j := hwp_j
          _ = w i := hij.symm
      exact (lt_irrefl _ this).elim
    · have hjm_le : j ≤ m := le_of_not_gt hjm
      by_cases hipeq : i = q
      · subst i
        right
        exact ⟨rfl, fun l h1 h2 => by
          have hl : l = q := by omega
          subst l
          exact le_rfl⟩
      · have hi_lt : i < q := lt_of_le_of_ne hiq hipeq
        have hle_m : w i ≤ w m := hle m (by omega) (by omega)
        have hlt : w q < w i := hq i hmp_i hi_lt
        exact (not_lt_of_ge (le_trans hle_m hm) hlt).elim
  · by_cases himeq : i = q
    · subst i
      right
      exact ⟨rfl, fun l h1 h2 => by
        have hl : l = q := by omega
        subst l
        exact le_rfl⟩
    · have hi_lt : i < q := lt_of_le_of_ne hiq himeq
      have hle_q : w i ≤ w q := hle q (by omega) (by omega)
      have hlt : w q < w i := hq i hmp_i hi_lt
      exact (not_lt_of_ge hle_q hlt).elim

private noncomputable def gridPoint (N i : ℕ) : I :=
  if h : 0 < N then
    ⟨((min i N : ℕ) : ℝ) / (N : ℝ),
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.mpr h).le,
      (div_le_one (Nat.cast_pos.mpr h)).2 (by exact_mod_cast min_le_right i N)⟩
  else ⟨0, by simp⟩

private lemma gridPoint_val {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) :
    (gridPoint N i : ℝ) = (i : ℝ) / (N : ℝ) := by
  simp [gridPoint, hN, Nat.min_eq_left hi]

private lemma wordPath_gridPoint {N i : ℕ} {r : ℝ} {k : ℕ → ℕ} (hN : 0 < N) (hi : i < N) :
    wordPath N r k (gridPoint N i) = (wordWalk k i : ℝ) / r := by
  have hval := gridPoint_val hN hi.le
  change (wordWalk k ⌊(N : ℝ) * (gridPoint N i : ℝ)⌋₊ : ℝ) / r = _
  rw [hval]
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  rw [mul_div_cancel₀ _ hNne, Nat.floor_natCast]

private lemma tendsto_I_of_tendsto_val {α : Type*} {l : Filter α} {u : α → I} {s : I}
    (h : Tendsto (fun a => (u a : ℝ)) l (𝓝 (s : ℝ))) : Tendsto u l (𝓝 s) := by
  rw [tendsto_iff_dist_tendsto_zero] at h ⊢
  simpa [Subtype.dist_eq, Real.dist_eq] using h

private lemma bddAbove_abs_sub_timeChange (sig : TimeChange 1) :
    BddAbove (Set.range fun t : I => |((sig t : ℝ) - (t : ℝ))|) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨t, rfl⟩
  simpa using TimeChange.abs_sub_le sig (by norm_num : (0 : ℝ) ≤ 1) t

private lemma abs_symm_apply_sub_le (sig : TimeChange 1) (x : I) :
    |(((sig.symm x : I) : ℝ) - (x : ℝ))| ≤ ⨆ t : I, |((sig t : ℝ) - (t : ℝ))| := by
  calc
    |(((sig.symm x : I) : ℝ) - (x : ℝ))| ≤
        ⨆ t : I, |(((sig.symm t : I) : ℝ) - (t : ℝ))| :=
      le_ciSup (bddAbove_abs_sub_timeChange sig.symm) x
    _ = ⨆ t : I, |((sig t : ℝ) - (t : ℝ))| := TimeChange.iSup_abs_sub_symm sig

private lemma tendsto_timeChange_of_hdisp (sig : ℕ → TimeChange 1)
    (hdisp : Tendsto (fun j => ⨆ t : I, |((sig j t : ℝ) - (t : ℝ))|) atTop (𝓝 0)) (s : I) :
    Tendsto (fun j => (sig j s : ℝ)) atTop (𝓝 (s : ℝ)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hdisp
  have hle := le_ciSup (bddAbove_abs_sub_timeChange (sig j)) s
  simpa [Subtype.dist_eq, Real.dist_eq] using hle

private lemma bddAbove_range_dist_comp (f g : D 1 ℝ) (sig : TimeChange 1) :
    BddAbove (Set.range fun t : I => dist (f (sig t)) (g t)) := by
  rcases bddAbove_range_dist f g sig.symm with ⟨C, hC⟩
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hmem : dist (f (sig t)) (g t) ∈
      Set.range fun s : I => dist (f s) (g (sig.symm s)) := by
    refine ⟨sig t, ?_⟩
    simp
  exact hC hmem

private lemma tendsto_of_dist_tendsto_zero {u v : ℕ → ℝ} {L : ℝ}
    (hv : Tendsto v atTop (𝓝 L)) (hd : Tendsto (fun j => dist (u j) (v j)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 L) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hv0 : Tendsto (fun j => dist (v j) L) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hv
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) (by simpa using hd.add hv0)
  exact dist_triangle (u j) (v j) L

private lemma isCadlag_tendsto_nhdsGE (f : D 1 ℝ) (s : I) :
    Tendsto f (𝓝[≥] s) (𝓝 (f s)) :=
  (continuousWithinAt_Ioi_iff_Ici).mp ((isCadlag f).isRightContinuous s)

private structure WordApprox where
  N : ℕ → ℕ
  r : ℕ → ℝ
  k : ℕ → ℕ → ℕ
  f : D 1 ℝ
  hN : Tendsto N atTop atTop
  hr : Tendsto r atTop atTop
  sig : ℕ → TimeChange 1
  hdisp : Tendsto (fun j => ⨆ t : I, |((sig j t : ℝ) - (t : ℝ))|) atTop (𝓝 0)
  herr : Tendsto (fun j => ⨆ t : I, dist (wordPath (N j) (r j) (k j) (sig j t)) (f t))
    atTop (𝓝 0)

private noncomputable def wordApprox_of_tendsto {N : ℕ → ℕ} {r : ℕ → ℝ} {k : ℕ → ℕ → ℕ}
    {f : D 1 ℝ} (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (hpath : Tendsto (fun j => wordPath (N j) (r j) (k j)) atTop (𝓝 f)) : WordApprox := by
  classical
  let h := (tendsto_iff_exists_timeChange).mp hpath
  let sig := Classical.choose h
  have hspec := Classical.choose_spec h
  exact ⟨N, r, k, f, hN, hr, sig, hspec.1, hspec.2⟩

private lemma tendsto_one_div_of_tendsto_atTop {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun j => (1 : ℝ) / (N j : ℝ)) atTop (𝓝 0) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hinv : Tendsto (fun j => ((N j : ℝ))⁻¹) atTop (𝓝 0) :=
    (hnat.comp hN).inv_tendsto_atTop
  simpa [one_div] using hinv

private lemma WordApprox.eventually_pos_N (d : WordApprox) : ∀ᶠ j in atTop, 0 < d.N j := by
  filter_upwards [d.hN.eventually_ge_atTop 1] with j hj
  omega

private lemma WordApprox.eventually_pos_r (d : WordApprox) : ∀ᶠ j in atTop, 0 < d.r j :=
  d.hr.eventually_gt_atTop 0

private lemma WordApprox.tendsto_sigma (d : WordApprox) (s : I) :
    Tendsto (fun j => (d.sig j s : ℝ)) atTop (𝓝 (s : ℝ)) :=
  tendsto_timeChange_of_hdisp d.sig d.hdisp s

private lemma WordApprox.tendsto_sigma_symm (d : WordApprox) (s : I) :
    Tendsto (fun j => ((d.sig j).symm s : ℝ)) atTop (𝓝 (s : ℝ)) := by
  apply tendsto_timeChange_of_hdisp (fun j => (d.sig j).symm)
  have hEq : (fun j => ⨆ t : I, |(((d.sig j).symm t : I) : ℝ) - (t : ℝ)|) =
      fun j => ⨆ t : I, |((d.sig j t : ℝ) - (t : ℝ))| := by
    funext j
    exact TimeChange.iSup_abs_sub_symm (d.sig j)
  rw [hEq]
  exact d.hdisp

private lemma WordApprox.herr_at (d : WordApprox) (τ : ℕ → I) :
    Tendsto (fun j => dist (wordPath (d.N j) (d.r j) (d.k j) (d.sig j (τ j))) (d.f (τ j)))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) d.herr
  exact le_ciSup (bddAbove_range_dist_comp
    (wordPath (d.N j) (d.r j) (d.k j)) d.f (d.sig j)) (τ j)

private lemma WordApprox.tendsto_symm_gridPoint (d : WordApprox) {i : ℕ → ℕ} {s : I}
    (_hiN : ∀ᶠ j in atTop, i j < d.N j)
    (hgrid : Tendsto (fun j => gridPoint (d.N j) (i j)) atTop (𝓝 s)) :
    Tendsto (fun j => (d.sig j).symm (gridPoint (d.N j) (i j))) atTop (𝓝 s) := by
  have hdiff : Tendsto
      (fun j => dist ((d.sig j).symm (gridPoint (d.N j) (i j))) (gridPoint (d.N j) (i j)))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) d.hdisp
    have hle := abs_symm_apply_sub_le (d.sig j) (gridPoint (d.N j) (i j))
    simpa [Subtype.dist_eq, Real.dist_eq] using hle
  have hg : Tendsto (fun j => dist (gridPoint (d.N j) (i j)) s) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hgrid
  refine tendsto_iff_dist_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) (by simpa using hdiff.add hg)
  exact dist_triangle _ _ _

private lemma WordApprox.tendsto_wordWalk_div_left (d : WordApprox) {s : I}
    (_hs : 0 < (s : ℝ)) {i : ℕ → ℕ}
    (hiN : ∀ᶠ j in atTop, i j < d.N j)
    (hfrac : Tendsto (fun j => (i j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)))
    (hi_lt : ∀ᶠ j in atTop, (gridPoint (d.N j) (i j) : ℝ) < (d.sig j s : ℝ)) :
    Tendsto (fun j => (wordWalk (d.k j) (i j) : ℝ) / d.r j) atTop
      (𝓝 (Function.leftLim d.f s)) := by
  have hNpos := d.eventually_pos_N
  have hgridR : Tendsto (fun j => (gridPoint (d.N j) (i j) : ℝ)) atTop (𝓝 (s : ℝ)) := by
    apply hfrac.congr'
    filter_upwards [hNpos, hiN] with j hj hlt
    exact (gridPoint_val hj hlt.le).symm
  have hgridI : Tendsto (fun j => gridPoint (d.N j) (i j)) atTop (𝓝 s) :=
    tendsto_I_of_tendsto_val hgridR
  let τ : ℕ → I := fun j => (d.sig j).symm (gridPoint (d.N j) (i j))
  have hτ_tendsto : Tendsto τ atTop (𝓝 s) := d.tendsto_symm_gridPoint hiN hgridI
  have hτ_lt : ∀ᶠ j in atTop, τ j < s := by
    filter_upwards [hi_lt] with j hj
    have h' : d.sig j (τ j) < d.sig j s := by simpa [τ] using hj
    exact (d.sig j).lt_iff_lt.mp h'
  have hτ_within : Tendsto τ atTop (𝓝[<] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ_tendsto, hτ_lt⟩
  have hftau : Tendsto (fun j => d.f (τ j)) atTop (𝓝 (Function.leftLim d.f s)) :=
    ((isCadlag d.f).tendsto_nhdsLT_leftLim s).comp hτ_within
  have hdiff := d.herr_at τ
  have hwordLim : Tendsto
      (fun j => wordPath (d.N j) (d.r j) (d.k j) (d.sig j (τ j))) atTop
      (𝓝 (Function.leftLim d.f s)) :=
    tendsto_of_dist_tendsto_zero hftau hdiff
  have hval : ∀ᶠ j in atTop,
      wordPath (d.N j) (d.r j) (d.k j) (d.sig j (τ j)) =
        (wordWalk (d.k j) (i j) : ℝ) / d.r j := by
    filter_upwards [hNpos, hiN] with j hj hlt
    simp only [τ, OrderIso.apply_symm_apply]
    exact wordPath_gridPoint hj hlt
  exact Tendsto.congr' hval hwordLim

private lemma WordApprox.tendsto_wordWalk_div_right (d : WordApprox) {s : I}
    (_hs : (s : ℝ) < 1) {i : ℕ → ℕ}
    (hiN : ∀ᶠ j in atTop, i j < d.N j)
    (hfrac : Tendsto (fun j => (i j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)))
    (hge : ∀ᶠ j in atTop, (d.sig j s : ℝ) ≤ (gridPoint (d.N j) (i j) : ℝ)) :
    Tendsto (fun j => (wordWalk (d.k j) (i j) : ℝ) / d.r j) atTop (𝓝 (d.f s)) := by
  have hNpos := d.eventually_pos_N
  have hgridR : Tendsto (fun j => (gridPoint (d.N j) (i j) : ℝ)) atTop (𝓝 (s : ℝ)) := by
    apply hfrac.congr'
    filter_upwards [hNpos, hiN] with j hj hlt
    exact (gridPoint_val hj hlt.le).symm
  have hgridI : Tendsto (fun j => gridPoint (d.N j) (i j)) atTop (𝓝 s) :=
    tendsto_I_of_tendsto_val hgridR
  let τ : ℕ → I := fun j => (d.sig j).symm (gridPoint (d.N j) (i j))
  have hτ_tendsto : Tendsto τ atTop (𝓝 s) := d.tendsto_symm_gridPoint hiN hgridI
  have hτ_ge : ∀ᶠ j in atTop, s ≤ τ j := by
    filter_upwards [hge] with j hj
    have h' : d.sig j s ≤ d.sig j (τ j) := by simpa [τ] using hj
    exact (d.sig j).le_iff_le.mp h'
  have hτ_within : Tendsto τ atTop (𝓝[≥] s) :=
    tendsto_nhdsWithin_iff.mpr ⟨hτ_tendsto, hτ_ge⟩
  have hftau : Tendsto (fun j => d.f (τ j)) atTop (𝓝 (d.f s)) :=
    (isCadlag_tendsto_nhdsGE d.f s).comp hτ_within
  have hdiff := d.herr_at τ
  have hwordLim : Tendsto
      (fun j => wordPath (d.N j) (d.r j) (d.k j) (d.sig j (τ j))) atTop (𝓝 (d.f s)) :=
    tendsto_of_dist_tendsto_zero hftau hdiff
  have hval : ∀ᶠ j in atTop,
      wordPath (d.N j) (d.r j) (d.k j) (d.sig j (τ j)) =
        (wordWalk (d.k j) (i j) : ℝ) / d.r j := by
    filter_upwards [hNpos, hiN] with j hj hlt
    simp only [τ, OrderIso.apply_symm_apply]
    exact wordPath_gridPoint hj hlt
  exact Tendsto.congr' hval hwordLim

private lemma WordApprox.tendsto_wordWalk_div_of_continuousAt (d : WordApprox) {s : I}
    (hcont : ContinuousAt d.f s) {i : ℕ → ℕ}
    (hiN : ∀ᶠ j in atTop, i j < d.N j)
    (hfrac : Tendsto (fun j => (i j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ))) :
    Tendsto (fun j => (wordWalk (d.k j) (i j) : ℝ) / d.r j) atTop (𝓝 (d.f s)) := by
  have hNpos := d.eventually_pos_N
  have hgridR : Tendsto (fun j => (gridPoint (d.N j) (i j) : ℝ)) atTop (𝓝 (s : ℝ)) := by
    apply hfrac.congr'
    filter_upwards [hNpos, hiN] with j hj hlt
    exact (gridPoint_val hj hlt.le).symm
  have hgridI : Tendsto (fun j => gridPoint (d.N j) (i j)) atTop (𝓝 s) :=
    tendsto_I_of_tendsto_val hgridR
  let τ : ℕ → I := fun j => (d.sig j).symm (gridPoint (d.N j) (i j))
  have hτ_tendsto : Tendsto τ atTop (𝓝 s) := d.tendsto_symm_gridPoint hiN hgridI
  have hftau : Tendsto (fun j => d.f (τ j)) atTop (𝓝 (d.f s)) :=
    hcont.tendsto.comp hτ_tendsto
  have hdiff := d.herr_at τ
  have hwordLim : Tendsto
      (fun j => wordPath (d.N j) (d.r j) (d.k j) (d.sig j (τ j))) atTop (𝓝 (d.f s)) :=
    tendsto_of_dist_tendsto_zero hftau hdiff
  have hval : ∀ᶠ j in atTop,
      wordPath (d.N j) (d.r j) (d.k j) (d.sig j (τ j)) =
        (wordWalk (d.k j) (i j) : ℝ) / d.r j := by
    filter_upwards [hNpos, hiN] with j hj hlt
    simp only [τ, OrderIso.apply_symm_apply]
    exact wordPath_gridPoint hj hlt
  exact Tendsto.congr' hval hwordLim

private lemma WordApprox.exists_ceilSplit (d : WordApprox) {s : I}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    ∃ p : ℕ → ℕ,
      (∀ᶠ j in atTop, p j < d.N j) ∧
      (∀ᶠ j in atTop, p j + 1 < d.N j) ∧
      (∀ᶠ j in atTop, (p j : ℝ) / (d.N j : ℝ) < (d.sig j s : ℝ)) ∧
      (∀ᶠ j in atTop, (d.sig j s : ℝ) ≤ ((p j + 1 : ℕ) : ℝ) / (d.N j : ℝ)) ∧
      Tendsto (fun j => (p j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)) := by
  let p : ℕ → ℕ := fun j => ⌈(d.N j : ℝ) * (d.sig j s : ℝ)⌉₊ - 1
  have hNpos := d.eventually_pos_N
  have hsig := d.tendsto_sigma s
  have hceil_pos : ∀ᶠ j in atTop, 1 ≤ ⌈(d.N j : ℝ) * (d.sig j s : ℝ)⌉₊ := by
    filter_upwards [hNpos, hsig.eventually (Ioi_mem_nhds hs0)] with j hj hsp
    exact Nat.one_le_ceil_iff.mpr (mul_pos (Nat.cast_pos.mpr hj) hsp)
  have hceil_succ : ∀ j, 1 ≤ ⌈(d.N j : ℝ) * (d.sig j s : ℝ)⌉₊ →
      p j + 1 = ⌈(d.N j : ℝ) * (d.sig j s : ℝ)⌉₊ := by
    intro j hc
    dsimp [p]
    omega
  have hp_cast : ∀ j, 1 ≤ ⌈(d.N j : ℝ) * (d.sig j s : ℝ)⌉₊ →
      ((p j : ℕ) : ℝ) = (⌈(d.N j : ℝ) * (d.sig j s : ℝ)⌉₊ : ℝ) - 1 := by
    intro j hc
    dsimp [p]
    rw [Nat.cast_sub hc]
    simp
  have hp_lt_sig : ∀ᶠ j in atTop, (p j : ℝ) / (d.N j : ℝ) < (d.sig j s : ℝ) := by
    filter_upwards [hNpos, hceil_pos] with j hj hc
    have hx0 : 0 ≤ (d.N j : ℝ) * (d.sig j s : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (d.sig j s).2.1
    have h1 : ((p j : ℕ) : ℝ) < (d.N j : ℝ) * (d.sig j s : ℝ) := by
      rw [hp_cast j hc]
      linarith [Nat.ceil_lt_add_one hx0]
    have hNreal : 0 < (d.N j : ℝ) := Nat.cast_pos.mpr hj
    rw [div_lt_iff₀ hNreal]
    simpa [mul_comm] using h1
  have hsig_le : ∀ᶠ j in atTop,
      (d.sig j s : ℝ) ≤ ((p j + 1 : ℕ) : ℝ) / (d.N j : ℝ) := by
    filter_upwards [hNpos, hceil_pos] with j hj hc
    rw [hceil_succ j hc]
    have hNreal : 0 < (d.N j : ℝ) := Nat.cast_pos.mpr hj
    rw [le_div_iff₀ hNreal]
    simpa [mul_comm] using Nat.le_ceil ((d.N j : ℝ) * (d.sig j s : ℝ))
  have hbound : ∀ᶠ j in atTop,
      (d.sig j s : ℝ) - 1 / (d.N j : ℝ) ≤ (p j : ℝ) / (d.N j : ℝ) ∧
        (p j : ℝ) / (d.N j : ℝ) ≤ (d.sig j s : ℝ) := by
    filter_upwards [hNpos, hceil_pos] with j hj hc
    have hNreal : 0 < (d.N j : ℝ) := Nat.cast_pos.mpr hj
    have hx0 : 0 ≤ (d.N j : ℝ) * (d.sig j s : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (d.sig j s).2.1
    constructor
    · have hp_ge : (d.N j : ℝ) * (d.sig j s : ℝ) - 1 ≤ ((p j : ℕ) : ℝ) := by
        rw [hp_cast j hc]
        linarith [Nat.le_ceil ((d.N j : ℝ) * (d.sig j s : ℝ))]
      have hdiv := div_le_div_of_nonneg_right hp_ge hNreal.le
      have hleft : ((d.N j : ℝ) * (d.sig j s : ℝ) - 1) / (d.N j : ℝ) =
          (d.sig j s : ℝ) - 1 / (d.N j : ℝ) := by
        field_simp [hNreal.ne']
      rwa [hleft] at hdiv
    · have h1 : ((p j : ℕ) : ℝ) < (d.N j : ℝ) * (d.sig j s : ℝ) := by
        rw [hp_cast j hc]
        linarith [Nat.ceil_lt_add_one hx0]
      rw [div_le_iff₀ hNreal]
      simpa [mul_comm] using h1.le
  have hsmall : ∀ᶠ j in atTop, 1 < ((1 - (s : ℝ)) / 2) * (d.N j : ℝ) := by
    have hc : 0 < (1 - (s : ℝ)) / 2 := by linarith
    have hto : Tendsto (fun j => ((1 - (s : ℝ)) / 2) * (d.N j : ℝ)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.comp d.hN).const_mul_atTop hc)
    exact hto.eventually (eventually_gt_atTop (1 : ℝ))
  have hsig_lt : ∀ᶠ j in atTop, (d.sig j s : ℝ) < (1 + (s : ℝ)) / 2 :=
    hsig.eventually (Iio_mem_nhds (by linarith : (s : ℝ) < (1 + (s : ℝ)) / 2))
  have hp_le_half : ∀ᶠ j in atTop, (p j : ℝ) / (d.N j : ℝ) < (1 + (s : ℝ)) / 2 :=
    hbound.and hsig_lt |>.mono (fun j h => lt_of_le_of_lt h.1.2 h.2)
  have hp_succ_lt : ∀ᶠ j in atTop, p j + 1 < d.N j := by
    filter_upwards [hNpos, hsmall, hp_le_half] with j hj hl hle
    have hNreal : 0 < (d.N j : ℝ) := Nat.cast_pos.mpr hj
    have hc : (1 - (s : ℝ)) / 2 = 1 - (1 + (s : ℝ)) / 2 := by ring
    rw [hc] at hl
    have hlt1 : ((p j : ℝ) + 1) / (d.N j : ℝ) < 1 := by
      have : (p j : ℝ) < (d.N j : ℝ) - 1 := by
        have := mul_lt_mul_of_pos_left hle hNreal
        field_simp [hNreal.ne'] at this
        linarith
      have : (p j : ℝ) + 1 < (d.N j : ℝ) := by linarith
      rw [div_lt_one hNreal]
      exact this
    have hcast : ((p j + 1 : ℕ) : ℝ) < (d.N j : ℝ) := by
      have : ((p j + 1 : ℕ) : ℝ) / (d.N j : ℝ) < 1 := by simpa using hlt1
      rwa [div_lt_one hNreal] at this
    exact_mod_cast hcast
  have hp_lt_N : ∀ᶠ j in atTop, p j < d.N j :=
    hp_succ_lt.mono (fun j h => by omega)
  have hlow : Tendsto (fun j => (d.sig j s : ℝ) - 1 / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)) := by
    simpa using hsig.sub (tendsto_one_div_of_tendsto_atTop d.hN)
  have hpRat : Tendsto (fun j => (p j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hsig
      (hbound.mono (fun j h => h.1)) (hbound.mono (fun j h => h.2))
  exact ⟨p, hp_lt_N, hp_succ_lt, hp_lt_sig, hsig_le, hpRat⟩

private lemma floor_mul_div_close {n : ℕ} (hn : 0 < n) {x : ℝ} (hx0 : 0 ≤ x) :
    dist (((⌊(n : ℝ) * x⌋₊ : ℕ) : ℝ) / (n : ℝ)) x ≤ 1 / (n : ℝ) := by
  let a : ℝ := (⌊(n : ℝ) * x⌋₊ : ℝ)
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hle : a ≤ (n : ℝ) * x := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n) hx0)
  have hlt : (n : ℝ) * x < a + 1 := Nat.lt_floor_add_one ((n : ℝ) * x)
  have hdivle : a / (n : ℝ) ≤ x := by
    rw [div_le_iff₀ hnR]
    simpa [mul_comm] using hle
  have hdiff : x - a / (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [le_div_iff₀ hnR]
    have hmul : (x - a / (n : ℝ)) * (n : ℝ) = x * (n : ℝ) - a := by
      field_simp [hnR.ne']
    rw [hmul]
    linarith
  rw [Real.dist_eq, abs_of_nonpos (by linarith), neg_sub]
  exact hdiff

private noncomputable def clampedFloorIdx (N : ℕ) (x : ℝ) : ℕ :=
  if 0 < N then min (⌊(N : ℝ) * x⌋₊) (N - 1) else 0

private lemma clampedFloorIdx_lt {N : ℕ} (hN : 0 < N) (x : ℝ) :
    clampedFloorIdx N x < N := by
  dsimp [clampedFloorIdx]
  rw [ite_eq_left hN]
  have hle : min (⌊(N : ℝ) * x⌋₊) (N - 1) ≤ N - 1 := min_le_right _ _
  omega

private lemma clampedFloorIdx_ratio {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Tendsto (fun j => (clampedFloorIdx (N j) x : ℝ) / (N j : ℝ)) atTop (𝓝 x) := by
  have hinv := tendsto_one_div_of_tendsto_atTop hN
  have hNpos := hN.eventually_ge_atTop 1
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hNpos] with j hj
  have hNlt : 0 < N j := by omega
  have hnR : 0 < (N j : ℝ) := Nat.cast_pos.mpr hNlt
  let f : ℕ := ⌊((N j : ℝ) * x)⌋₊
  let c : ℕ := clampedFloorIdx (N j) x
  have hclose := floor_mul_div_close hNlt hx0
  have hfdist : dist ((f : ℝ) / (N j : ℝ)) x ≤ 1 / (N j : ℝ) := hclose
  have hbound : dist ((c : ℝ) / (N j : ℝ)) x ≤ 1 / (N j : ℝ) := by
    dsimp [c, clampedFloorIdx]
    rw [ite_eq_left hNlt]
    by_cases hfc : f ≤ N j - 1
    · rw [min_eq_left hfc]
      exact hfdist
    · have hfge : N j ≤ f := by omega
      have hfle : f ≤ N j :=
        Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg (N j)) hx1)
      have hfeq : f = N j := le_antisymm hfle hfge
      have hxeq : x = 1 := by
        have hff : (f : ℝ) = (N j : ℝ) := by exact_mod_cast hfeq
        have hcast : (N j : ℝ) ≤ (N j : ℝ) * x := by
          have hfloor : (f : ℝ) ≤ (N j : ℝ) * x :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg (N j)) hx0)
          simpa [hff] using hfloor
        have : (1 : ℝ) ≤ x := (le_mul_iff_one_le_right hnR).mp (by simpa [mul_comm] using hcast)
        linarith
      have hmin : min f (N j - 1) = N j - 1 := by
        rw [hfeq]
        exact Nat.min_eq_right (by omega)
      rw [hmin, hxeq]
      have hcalc : (((N j - 1 : ℕ) : ℝ) / (N j : ℝ)) = 1 - 1 / (N j : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ N j), Nat.cast_one, sub_div, div_self hnR.ne']
      rw [hcalc, Real.dist_eq]
      have hneg : (1 - 1 / (N j : ℝ)) - 1 = -(1 / (N j : ℝ)) := by ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
  exact hbound

private lemma exists_first_hit_eq {w : ℕ → ℤ} {m : ℕ} {v : ℤ}
    (hstep : ∀ i, w i - 1 ≤ w (i + 1))
    (hnext : v < w (m + 1)) (hex : ∃ k, m < k ∧ w k ≤ v) :
    ∃ q, m < q ∧ w q = v ∧ ∀ l, m < l → l < q → v < w l := by
  classical
  let P : ℕ → Prop := fun k => m < k ∧ w k ≤ v
  have hP : ∃ k, P k := hex
  let q := Nat.find hP
  have hqspec : P q := Nat.find_spec hP
  have hqmin : ∀ l, l < q → ¬ P l := fun l hl => Nat.find_min hP hl
  have hqgt : m + 1 < q := by
    have hge : m < q := hqspec.1
    by_contra hnot
    have hq1 : q = m + 1 := by omega
    have := hqspec.2
    rw [hq1] at this
    exact not_lt_of_ge this hnext
  have hqprev : v < w (q - 1) := by
    have hlt : q - 1 < q := Nat.sub_lt (by omega) (by norm_num)
    have hnot := hqmin (q - 1) hlt
    have hmq : m < q - 1 := by omega
    have hnotle : ¬ w (q - 1) ≤ v := fun hle => hnot ⟨hmq, hle⟩
    exact lt_of_not_ge hnotle
  have hqeqv : w q = v := by
    have hq' : (q - 1) + 1 = q := Nat.sub_add_cancel (by omega)
    have hs := hstep (q - 1)
    rw [hq'] at hs
    have hge : v ≤ w q := by omega
    exact le_antisymm hqspec.2 hge
  refine ⟨q, hqspec.1, hqeqv, ?_⟩
  intro l hml hlq
  have hnot := hqmin l hlq
  have hnotle : ¬ w l ≤ v := fun hle => hnot ⟨hml, hle⟩
  exact lt_of_not_ge hnotle

private lemma local_right_gap {f : D 1 ℝ} {u : I} {c : ℝ} (hval : c < f u) :
    ∃ ε > 0, ∃ η > 0, ∀ v : I, (u : ℝ) ≤ (v : ℝ) → (v : ℝ) < (u : ℝ) + η →
      c + ε ≤ f v := by
  let δ : ℝ := f u - c
  have hδ : 0 < δ := sub_pos.mpr hval
  let ε : ℝ := δ / 2
  have hε : 0 < ε := half_pos hδ
  have hfu : c + ε < f u := by dsimp [ε, δ]; linarith
  have hR : ∀ᶠ v in 𝓝[>] u, c + ε < f v :=
    ((isCadlag f).isRightContinuous u).eventually (Ioi_mem_nhds hfu)
  rcases Metric.mem_nhdsWithin_iff.mp hR with ⟨η, hηpos, hη⟩
  refine ⟨ε, hε, η, hηpos, ?_⟩
  intro v huv hvu
  rcases eq_or_lt_of_le huv with heq | hlt
  · have hvu_eq : v = u := (Subtype.ext heq).symm
    rw [hvu_eq]
    exact hfu.le
  · have hdist : dist v u < η := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hlt)]
      linarith
    exact (hη ⟨by simpa [Metric.mem_ball, Subtype.dist_eq] using hdist, hlt⟩).le

private lemma local_gap_of_lt_leftLim {f : D 1 ℝ} {u : I} {c : ℝ}
    (hval : c < f u) (hleft : c < Function.leftLim f u) :
    ∃ ε > 0, ∃ η > 0, ∀ v : I, |(v : ℝ) - (u : ℝ)| < η → c + ε ≤ f v := by
  rcases local_right_gap (f := f) (u := u) hval with ⟨εR, hεR, ηR, hηR, hR⟩
  let δ : ℝ := Function.leftLim f u - c
  have hδ : 0 < δ := sub_pos.mpr hleft
  let εL : ℝ := δ / 2
  have hεL : 0 < εL := half_pos hδ
  have hfl : c + εL < Function.leftLim f u := by dsimp [εL, δ]; linarith
  have hL : ∀ᶠ v in 𝓝[<] u, c + εL < f v :=
    ((isCadlag f).tendsto_nhdsLT_leftLim u).eventually (Ioi_mem_nhds hfl)
  rcases Metric.mem_nhdsWithin_iff.mp hL with ⟨ηL, hηLpos, hηL⟩
  let ε := min εR εL
  let η := min ηR ηL
  have hε : 0 < ε := lt_min hεR hεL
  have hη : 0 < η := lt_min hηR hηLpos
  refine ⟨ε, hε, η, hη, ?_⟩
  intro v hv
  rcases lt_trichotomy v u with hlt | heq | hgt
  · have hdist : dist v u < ηL := by
      have hv' : |(v : ℝ) - (u : ℝ)| < η := hv
      have hηle : η ≤ ηL := min_le_right _ _
      have h1 : |(v : ℝ) - (u : ℝ)| < ηL := lt_of_lt_of_le hv' hηle
      simpa [Subtype.dist_eq, Real.dist_eq] using h1
    have hgap : c + εL < f v := hηL ⟨by simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hdist, hlt⟩
    have hm : min εR εL ≤ εL := min_le_right _ _
    linarith
  · have hgap := hR u le_rfl (by linarith)
    rw [heq]
    have hm : min εR εL ≤ εR := min_le_left _ _
    linarith
  · have hdist : dist v u < ηR := by
      have hv' : |(v : ℝ) - (u : ℝ)| < η := hv
      have hηle : η ≤ ηR := min_le_left _ _
      have h1 : |(v : ℝ) - (u : ℝ)| < ηR := lt_of_lt_of_le hv' hηle
      simpa [Subtype.dist_eq, Real.dist_eq] using h1
    have hgtR : (u : ℝ) < (v : ℝ) := by exact_mod_cast hgt
    have hltu : (v : ℝ) < (u : ℝ) + ηR := by
      have hdistR := hdist
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (sub_pos.mpr hgtR)] at hdistR
      linarith
    have hgap : c + εR ≤ f v := hR v hgt.le hltu
    have hm : min εR εL ≤ εR := min_le_left _ _
    linarith

private lemma exists_uniform_gap_of_lt_leftLim {f : D 1 ℝ} {s t c : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1)
    (hval : ∀ u : I, s ≤ (u : ℝ) → (u : ℝ) ≤ t → c < f u)
    (hleft : ∀ u : I, s ≤ (u : ℝ) → (u : ℝ) ≤ t → c < Function.leftLim f u) :
    ∃ δ > 0, ∀ u : I, s ≤ (u : ℝ) → (u : ℝ) ≤ t → c + δ ≤ f u := by
  classical
  have hloc : ∀ p : Set.Icc s t, ∃ ε > 0, ∃ η > 0,
      ∀ v : I, |(v : ℝ) - (p : ℝ)| < η → c + ε ≤ f v := by
    intro p
    let u : I := ⟨p.1, le_trans hs0 p.2.1, le_trans p.2.2 ht1⟩
    exact local_gap_of_lt_leftLim (hval u p.2.1 p.2.2) (hleft u p.2.1 p.2.2)
  choose ε hεpos η hηpos hloc' using hloc
  have hcover : Set.Icc s t ⊆ ⋃ p : Set.Icc s t, Metric.ball (p : ℝ) (η p) := by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hηpos ⟨x, hx⟩)⟩
  obtain ⟨F, hFcover⟩ := isCompact_Icc.elim_finite_subcover
    (fun p : Set.Icc s t => Metric.ball (p : ℝ) (η p))
    (fun _ => Metric.isOpen_ball) hcover
  have hFne : F.Nonempty := by
    rcases F.eq_empty_or_nonempty with rfl | h
    · exfalso
      have hs_mem : s ∈ Set.Icc s t := ⟨le_rfl, hst⟩
      have := hFcover hs_mem
      simp at this
    · exact h
  let δ : ℝ := F.inf' hFne (fun p => ε p / 2)
  have hδpos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact half_pos (hεpos p)
  refine ⟨δ, hδpos, ?_⟩
  intro u hu0 hu1
  have huK : (u : ℝ) ∈ Set.Icc s t := ⟨hu0, hu1⟩
  rcases Set.mem_iUnion₂.mp (hFcover huK) with ⟨p, hpF, hball⟩
  have hdist : |(u : ℝ) - (p : ℝ)| < η p := by
    simpa [Metric.mem_ball, Real.dist_eq] using hball
  have hgap := hloc' p u hdist
  have hδle : δ ≤ ε p / 2 := by
    dsimp [δ]
    exact Finset.inf'_le (f := fun p : Set.Icc s t => ε p / 2) hpF
  linarith

private lemma exists_uniform_gap_of_leftLim_Ioc {f : D 1 ℝ} {s t c : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1)
    (hval : ∀ u : I, s ≤ (u : ℝ) → (u : ℝ) ≤ t → c < f u)
    (hleft : ∀ u : I, s < (u : ℝ) → (u : ℝ) ≤ t → c < Function.leftLim f u) :
    ∃ δ > 0, ∀ u : I, s ≤ (u : ℝ) → (u : ℝ) ≤ t → c + δ ≤ f u := by
  let u0 : I := ⟨s, hs0, le_trans hst ht1⟩
  rcases local_right_gap (f := f) (u := u0) (hval u0 le_rfl hst) with
    ⟨ε, hε, η, hη, hlocal⟩
  by_cases hts : t ≤ s + η / 2
  · refine ⟨ε, hε, ?_⟩
    intro u hu0 hu1
    exact hlocal u hu0 (by linarith)
  · have hst' : s + η / 2 ≤ t := le_of_not_ge hts
    have hs'0 : 0 ≤ s + η / 2 := by linarith
    have hmid := exists_uniform_gap_of_lt_leftLim (f := f) hs'0 hst' ht1
      (fun u hu0 hu1 => hval u (by linarith) hu1)
      (fun u hu0 hu1 => hleft u (by linarith) hu1)
    rcases hmid with ⟨δ1, hδ1, hgap1⟩
    refine ⟨min ε δ1, lt_min hε hδ1, ?_⟩
    intro u hu0 hu1
    by_cases hu : (u : ℝ) ≤ s + η / 2
    · have hlocu := hlocal u hu0 (by linarith)
      have hm : min ε δ1 ≤ ε := min_le_left _ _
      linarith
    · have hu' : s + η / 2 ≤ (u : ℝ) := le_of_not_ge hu
      have hgapu := hgap1 u hu' hu1
      have hm : min ε δ1 ≤ δ1 := min_le_right _ _
      linarith

private lemma continuousAt_of_leftLim_eq {p : D 1 ℝ} {t : I}
    (hp : Function.leftLim p t = p t) : ContinuousAt p t := by
  rw [continuousAt_iff_continuous_left'_right']
  constructor
  · show Tendsto p (𝓝[<] t) (𝓝 (p t))
    simpa [hp] using (isCadlag p).tendsto_nhdsLT_leftLim t
  · exact (isCadlag p).isRightContinuous t

private lemma WordApprox.eventually_value_ge (d : WordApprox)
    {sI tI s'I t'I : I} (hss' : sI < s'I) (ht't : t'I < tI)
    {c δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u : I, sI ≤ u → u ≤ tI → c + δ ≤ d.f u) :
    ∀ᶠ j in atTop, ∀ i : ℕ, i < d.N j →
      (s'I : ℝ) ≤ (i : ℝ) / (d.N j : ℝ) → (i : ℝ) / (d.N j : ℝ) ≤ (t'I : ℝ) →
      c + δ / 2 ≤ (wordWalk (d.k j) i : ℝ) / d.r j := by
  let ε : ℝ := min (((s'I : ℝ) - (sI : ℝ)) / 2) (((tI : ℝ) - (t'I : ℝ)) / 2)
  have hε : 0 < ε := by
    have h1 : 0 < (s'I : ℝ) - (sI : ℝ) := sub_pos.mpr (by exact_mod_cast hss')
    have h2 : 0 < (tI : ℝ) - (t'I : ℝ) := sub_pos.mpr (by exact_mod_cast ht't)
    exact lt_min (half_pos h1) (half_pos h2)
  have hNpos := d.eventually_pos_N
  have hrpos := d.eventually_pos_r
  have hdisp_small : ∀ᶠ j in atTop,
      (⨆ t : I, |((d.sig j t : ℝ) - (t : ℝ))|) < ε :=
    d.hdisp.eventually (Iio_mem_nhds hε)
  have herr_small : ∀ᶠ j in atTop,
      (⨆ t : I, dist (wordPath (d.N j) (d.r j) (d.k j) (d.sig j t)) (d.f t)) < δ / 4 :=
    d.herr.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hNpos, hrpos, hdisp_small, herr_small] with j hNj hrj hdispj herrj
  intro i hiN hlo hhi
  have hgridv : (gridPoint (d.N j) i : ℝ) = (i : ℝ) / (d.N j : ℝ) :=
    gridPoint_val hNj hiN.le
  let g : I := gridPoint (d.N j) i
  have hg_lo : s'I ≤ g := by
    change (s'I : ℝ) ≤ (g : ℝ)
    rw [hgridv]
    exact hlo
  have hg_hi : g ≤ t'I := by
    change (g : ℝ) ≤ (t'I : ℝ)
    rw [hgridv]
    exact hhi
  let τ : I := (d.sig j).symm g
  have hτ_abs : |(τ : ℝ) - (g : ℝ)| ≤
      ⨆ t : I, |((d.sig j t : ℝ) - (t : ℝ))| := abs_symm_apply_sub_le (d.sig j) g
  have hτ_dist : |(τ : ℝ) - (g : ℝ)| < ε := lt_of_le_of_lt hτ_abs hdispj
  have hτ_lo : sI ≤ τ := by
    change (sI : ℝ) ≤ (τ : ℝ)
    have hgle : (s'I : ℝ) ≤ (g : ℝ) := hg_lo
    have hεle : ε ≤ ((s'I : ℝ) - (sI : ℝ)) / 2 := min_le_left _ _
    have hgτ : (g : ℝ) - (τ : ℝ) < ε := by
      have := abs_lt.mp hτ_dist
      linarith
    have : (sI : ℝ) < (s'I : ℝ) := by exact_mod_cast hss'
    linarith
  have hτ_hi : τ ≤ tI := by
    change (τ : ℝ) ≤ (tI : ℝ)
    have hgle : (g : ℝ) ≤ (t'I : ℝ) := hg_hi
    have hεle : ε ≤ ((tI : ℝ) - (t'I : ℝ)) / 2 := min_le_right _ _
    have hτg : (τ : ℝ) - (g : ℝ) < ε := (abs_lt.mp hτ_dist).2
    have : (t'I : ℝ) < (tI : ℝ) := by exact_mod_cast ht't
    linarith
  have hgapτ : c + δ ≤ d.f τ := hgap τ hτ_lo hτ_hi
  have hdist_sup : dist (wordPath (d.N j) (d.r j) (d.k j) (d.sig j τ)) (d.f τ) < δ / 4 := by
    have hle := le_ciSup (bddAbove_range_dist_comp
      (wordPath (d.N j) (d.r j) (d.k j)) d.f (d.sig j)) τ
    exact lt_of_le_of_lt hle herrj
  have hwp : wordPath (d.N j) (d.r j) (d.k j) (d.sig j τ) =
      (wordWalk (d.k j) i : ℝ) / d.r j := by
    simp only [τ, OrderIso.apply_symm_apply]
    exact wordPath_gridPoint hNj hiN
  rw [hwp] at hdist_sup
  have hreal : |(wordWalk (d.k j) i : ℝ) / d.r j - d.f τ| < δ / 4 := by
    simpa [Real.dist_eq] using hdist_sup
  have := (abs_lt.mp hreal).1
  linarith

private lemma WordApprox.eventually_value_ge_left (d : WordApprox)
    {sI tI t'I : I} (ht't : t'I < tI)
    {c δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u : I, sI ≤ u → u ≤ tI → c + δ ≤ d.f u) :
    ∀ᶠ j in atTop, ∀ i : ℕ, i < d.N j →
      (sI : ℝ) ≤ (i : ℝ) / (d.N j : ℝ) → (i : ℝ) / (d.N j : ℝ) ≤ (t'I : ℝ) →
      (d.sig j sI : ℝ) ≤ (i : ℝ) / (d.N j : ℝ) →
      c + δ / 2 ≤ (wordWalk (d.k j) i : ℝ) / d.r j := by
  let ε : ℝ := ((tI : ℝ) - (t'I : ℝ)) / 2
  have hε : 0 < ε := by
    have h2 : 0 < (tI : ℝ) - (t'I : ℝ) := sub_pos.mpr (by exact_mod_cast ht't)
    exact half_pos h2
  have hNpos := d.eventually_pos_N
  have hrpos := d.eventually_pos_r
  have hdisp_small : ∀ᶠ j in atTop,
      (⨆ t : I, |((d.sig j t : ℝ) - (t : ℝ))|) < ε :=
    d.hdisp.eventually (Iio_mem_nhds hε)
  have herr_small : ∀ᶠ j in atTop,
      (⨆ t : I, dist (wordPath (d.N j) (d.r j) (d.k j) (d.sig j t)) (d.f t)) < δ / 4 :=
    d.herr.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hNpos, hrpos, hdisp_small, herr_small] with j hNj hrj hdispj herrj
  intro i hiN hlo hhi hge
  have hgridv : (gridPoint (d.N j) i : ℝ) = (i : ℝ) / (d.N j : ℝ) :=
    gridPoint_val hNj hiN.le
  let g : I := gridPoint (d.N j) i
  have hg_lo : sI ≤ g := by
    change (sI : ℝ) ≤ (g : ℝ)
    rw [hgridv]
    exact hlo
  have hg_hi : g ≤ t'I := by
    change (g : ℝ) ≤ (t'I : ℝ)
    rw [hgridv]
    exact hhi
  let τ : I := (d.sig j).symm g
  have hsigle : d.sig j sI ≤ g := by
    change ((d.sig j sI : I) : ℝ) ≤ (g : ℝ)
    rw [hgridv]
    exact hge
  have hτ_lo : sI ≤ τ := by
    have h' : d.sig j sI ≤ d.sig j τ := by simpa [τ] using hsigle
    exact (d.sig j).le_iff_le.mp h'
  have hτ_abs : |(τ : ℝ) - (g : ℝ)| ≤
      ⨆ t : I, |((d.sig j t : ℝ) - (t : ℝ))| := abs_symm_apply_sub_le (d.sig j) g
  have hτ_dist : |(τ : ℝ) - (g : ℝ)| < ε := lt_of_le_of_lt hτ_abs hdispj
  have hτ_hi : τ ≤ tI := by
    change (τ : ℝ) ≤ (tI : ℝ)
    have hgle : (g : ℝ) ≤ (t'I : ℝ) := hg_hi
    have hτg : (τ : ℝ) - (g : ℝ) < ε := (abs_lt.mp hτ_dist).2
    have : (t'I : ℝ) < (tI : ℝ) := by exact_mod_cast ht't
    dsimp [ε] at hτg
    linarith
  have hgapτ : c + δ ≤ d.f τ := hgap τ hτ_lo hτ_hi
  have hdist_sup : dist (wordPath (d.N j) (d.r j) (d.k j) (d.sig j τ)) (d.f τ) < δ / 4 := by
    have hle := le_ciSup (bddAbove_range_dist_comp
      (wordPath (d.N j) (d.r j) (d.k j)) d.f (d.sig j)) τ
    exact lt_of_le_of_lt hle herrj
  have hwp : wordPath (d.N j) (d.r j) (d.k j) (d.sig j τ) =
      (wordWalk (d.k j) i : ℝ) / d.r j := by
    simp only [τ, OrderIso.apply_symm_apply]
    exact wordPath_gridPoint hNj hiN
  rw [hwp] at hdist_sup
  have hreal : |(wordWalk (d.k j) i : ℝ) / d.r j - d.f τ| < δ / 4 := by
    simpa [Real.dist_eq] using hdist_sup
  have := (abs_lt.mp hreal).1
  linarith

private lemma diagonal_pair
    {Q : ℕ → ℕ → ℕ → Prop}
    {C : ℕ → ℕ → ℕ → ℝ → Prop}
    (h : ∀ ε > 0, ∀ᶠ j in atTop, ∃ p q, Q j p q ∧ C j p q ε)
    (hC_mono : ∀ j p q ε δ, C j p q ε → ε ≤ δ → C j p q δ) :
    ∃ p q : ℕ → ℕ, (∀ᶠ j in atTop, Q j (p j) (q j)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, C j (p j) (q j) ε := by
  classical
  let εf : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεpos : ∀ n, 0 < εf n := by intro n; dsimp [εf]; positivity
  have hJex : ∀ n, ∃ J, ∀ j ≥ J, ∃ p q, Q j p q ∧ C j p q (εf n) :=
    fun n => eventually_atTop.mp (h (εf n) (hεpos n))
  let J : ℕ → ℕ := fun n => Classical.choose (hJex n)
  have hJ : ∀ n j, J n ≤ j → ∃ p q, Q j p q ∧ C j p q (εf n) :=
    fun n j hj => (Classical.choose_spec (hJex n)) j hj
  let K : ℕ → ℕ := fun n => Nat.rec (J 0) (fun m km => max (km + 1) (J (m + 1))) n
  have hK_succ : ∀ n, K (n + 1) = max (K n + 1) (J (n + 1)) := fun _ => rfl
  have hKJ : ∀ n, J n ≤ K n := by
    intro n
    induction n with
    | zero => simp [K]
    | succ n ih =>
      rw [hK_succ]
      exact le_max_right _ _
  have hKstrict : ∀ n, K n < K (n + 1) := by
    intro n
    rw [hK_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hKmono : ∀ m n, m ≤ n → K m ≤ K n := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hKstrict _).le
  have hKge : ∀ n, n ≤ K n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := hKstrict n; omega
  have hKs : StrictMono K := strictMono_nat_of_lt_succ hKstrict
  let step : ℕ → ℕ → ℕ := fun j m =>
    @dite ℕ (K (m + 1) ≤ j + 1) (Classical.propDecidable (K (m + 1) ≤ j + 1))
      (fun _ => m + 1) (fun _ => m)
  let idx : ℕ → ℕ := fun j => Nat.rec 0 step j
  have idx_zero : idx 0 = 0 := rfl
  have idx_succ : ∀ j, idx (j + 1) =
      @dite ℕ (K (idx j + 1) ≤ j + 1) (Classical.propDecidable (K (idx j + 1) ≤ j + 1))
        (fun _ => idx j + 1) (fun _ => idx j) := fun _ => rfl
  have idx_le : ∀ j, idx j ≤ j := by
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      rw [idx_succ]
      rcases le_or_gt (K (idx j + 1)) (j + 1) with h | h
      · rw [dite_eq_left h]
        omega
      · rw [dite_eq_right (not_le.mpr h)]
        omega
  have idx_mono : ∀ j, idx j ≤ idx (j + 1) := by
    intro j
    rw [idx_succ]
    rcases le_or_gt (K (idx j + 1)) (j + 1) with h | h
    · rw [dite_eq_left h]
      omega
    · rw [dite_eq_right (not_le.mpr h)]
  have idx_spec_or : ∀ j, K (idx j) ≤ j ∨ idx j = 0 := by
    intro j
    induction j with
    | zero =>
      right
      exact idx_zero
    | succ j ih =>
      rw [idx_succ]
      rcases le_or_gt (K (idx j + 1)) (j + 1) with h | h
      · rw [dite_eq_left h]
        left
        exact h
      · rw [dite_eq_right (not_le.mpr h)]
        rcases ih with hK | hzero
        · left
          omega
        · right
          exact hzero
  have idx_spec : ∀ j, K 0 ≤ j → K (idx j) ≤ j := by
    intro j h0
    rcases idx_spec_or j with hK | hzero
    · exact hK
    · simpa [hzero] using h0
  have hidx_ge : ∀ j n, K n ≤ j → n ≤ idx j := by
    intro j
    induction j with
    | zero =>
      intro n h
      have hn0 : n = 0 := by
        have := hKge n
        omega
      subst n
      exact Nat.zero_le _
    | succ j ih =>
      intro n hKnj
      rcases le_or_gt (K n) j with hle | hlt
      · exact le_trans (ih n hle) (idx_mono j)
      · have hKneq : K n = j + 1 := by omega
        rcases le_or_gt (K 0) j with h0 | h0lt
        · have hKidx : K (idx j) ≤ j := idx_spec j h0
          have hm_lt_n : idx j < n := by
            have hnotle : ¬ (n ≤ idx j) := by
              intro hnle
              have := hKs.monotone hnle
              omega
            exact lt_of_not_ge hnotle
          have hn_le_succ : n ≤ idx j + 1 := by
            have hnot : ¬ (idx j + 1 < n) := by
              intro hgt
              have hKmid_lt : K (idx j + 1) < K n := hKs hgt
              have hKmid : K (idx j + 1) ≤ j := by omega
              have hle_idx : idx j + 1 ≤ idx j := ih (idx j + 1) hKmid
              omega
            exact le_of_not_gt hnot
          have hneq : n = idx j + 1 := by omega
          rw [idx_succ, hneq]
          have hcond : K (idx j + 1) ≤ j + 1 := by
            rw [← hneq]
            exact hKnj
          rw [dite_eq_left hcond]
        · have hK0le : K 0 ≤ j + 1 := le_trans (hKs.monotone (Nat.zero_le n)) hKnj
          have hK0eq : K 0 = j + 1 := by omega
          have hn0 : n = 0 := by
            have hKeq : K n = K 0 := by omega
            exact hKs.injective hKeq
          subst n
          exact Nat.zero_le _
  have hidx_K : ∀ n j, K n ≤ j → K (idx j) ≤ j := by
    intro n j hKnj
    exact idx_spec j (le_trans (hKs.monotone (Nat.zero_le n)) hKnj)
  have hJidx : ∀ j, K 0 ≤ j → J (idx j) ≤ j := by
    intro j h0
    exact le_trans (hKJ (idx j)) (hidx_K 0 j h0)
  let pq : ℕ → ℕ × ℕ := fun j =>
    @dite (ℕ × ℕ) (K 0 ≤ j) (Classical.propDecidable (K 0 ≤ j))
      (fun h0 =>
        (Classical.choose (hJ (idx j) j (hJidx j h0)),
         Classical.choose (Classical.choose_spec (hJ (idx j) j (hJidx j h0)))))
      (fun _ => (0, 0))
  let p : ℕ → ℕ := fun j => (pq j).1
  let q : ℕ → ℕ := fun j => (pq j).2
  have hpq_spec : ∀ j (h0 : K 0 ≤ j),
      Q j (p j) (q j) ∧ C j (p j) (q j) (εf (idx j)) := by
    intro j h0
    simp only [pq, dite_eq_left h0, p, q]
    exact Classical.choose_spec (Classical.choose_spec (hJ (idx j) j (hJidx j h0)))
  refine ⟨p, q, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (K 0)] with j hj
    exact (hpq_spec j hj).1
  · intro ε hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
    have hεfn : εf n ≤ ε := by
      dsimp [εf]
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      have h1 : 1 < (n : ℝ) * ε := by
        rw [div_lt_iff₀ hε] at hn
        exact hn
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    filter_upwards [eventually_ge_atTop (K n)] with j hj
    have h0 : K 0 ≤ j := le_trans (hKmono 0 n (Nat.zero_le n)) hj
    have hidx : n ≤ idx j := hidx_ge j n hj
    have hdenNat : n + 1 ≤ idx j + 1 := Nat.add_le_add_right hidx 1
    have hle_idx : εf (idx j) ≤ εf n := by
      dsimp [εf]
      apply one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
      exact_mod_cast hdenNat
    exact hC_mono j (p j) (q j) (εf (idx j)) ε (hpq_spec j h0).2 (le_trans hle_idx hεfn)

private lemma limit_ineq_of_sequences (d : WordApprox)
    {z : I → ℝ} {dl : I → I → ℝ} {zn : ℕ → ℕ → ℝ} {dn : ℕ → ℕ → ℕ → ℝ}
    (hz : ∀ (i : ℕ → ℕ) (s : I), (∀ᶠ j in atTop, i j < d.N j) →
      Tendsto (fun j => (i j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)) →
        Tendsto (fun j => zn j (i j)) atTop (𝓝 (z s)))
    (hd : ∀ (i l : ℕ → ℕ) (s t : I), (∀ᶠ j in atTop, i j < d.N j) →
      (∀ᶠ j in atTop, l j < d.N j) →
      Tendsto (fun j => (i j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)) →
      Tendsto (fun j => (l j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (t : ℝ)) →
        Tendsto (fun j => dn j (i j) (l j)) atTop (𝓝 (dl s t)))
    (hsep : ∀ j p q, p ≤ q → q < d.N j → ClosedInterval (wordWalk (d.k j)) (d.N j) p q →
      ∀ i l, p ≤ i → i ≤ q → l < d.N j → (l < p ∨ q < l) →
        zn j i - max (zn j p) (zn j q) ≤ dn j i l)
    {a u b t : I} {p q i l : ℕ → ℕ}
    (hpq : ∀ᶠ j in atTop, p j ≤ q j)
    (hqN : ∀ᶠ j in atTop, q j < d.N j)
    (hi_mem : ∀ᶠ j in atTop, p j ≤ i j ∧ i j ≤ q j)
    (hlN : ∀ᶠ j in atTop, l j < d.N j)
    (hl_out : ∀ᶠ j in atTop, l j < p j ∨ q j < l j)
    (hclosed : ∀ᶠ j in atTop, ClosedInterval (wordWalk (d.k j)) (d.N j) (p j) (q j))
    (hp : Tendsto (fun j => (p j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (a : ℝ)))
    (hq : Tendsto (fun j => (q j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (b : ℝ)))
    (hi : Tendsto (fun j => (i j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (u : ℝ)))
    (hl : Tendsto (fun j => (l j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (t : ℝ))) :
    z u - max (z a) (z b) ≤ dl u t := by
  have hiN : ∀ᶠ j in atTop, i j < d.N j := by
    filter_upwards [hi_mem, hqN] with j hm hqj
    exact lt_of_le_of_lt hm.2 hqj
  have hpN : ∀ᶠ j in atTop, p j < d.N j := by
    filter_upwards [hpq, hqN] with j hpqj hqj
    exact lt_of_le_of_lt hpqj hqj
  have hev : ∀ᶠ j in atTop,
      zn j (i j) - max (zn j (p j)) (zn j (q j)) ≤ dn j (i j) (l j) := by
    filter_upwards [hpq, hqN, hi_mem, hlN, hl_out, hclosed] with j hpqj hqj hm hlNj hout hcl
    exact hsep j (p j) (q j) hpqj hqj hcl (i j) (l j) hm.1 hm.2 hlNj hout
  have hleft : Tendsto
      (fun j => zn j (i j) - max (zn j (p j)) (zn j (q j))) atTop
      (𝓝 (z u - max (z a) (z b))) :=
    (hz i u hiN hi).sub ((hz p a hpN hp).max (hz q b hqN hq))
  have hright : Tendsto (fun j => dn j (i j) (l j)) atTop (𝓝 (dl u t)) :=
    hd i l u t hiN hlN hi hl
  exact le_of_tendsto_of_tendsto hleft hright hev

private lemma exists_choice_indices {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {a u b t : I} (_hab : a < b) (hau : a ≤ u) (hub : u ≤ b) (hout : t < a ∨ b < t)
    (hb1 : b < 1) {p q : ℕ → ℕ}
    (hpq : ∀ᶠ j in atTop, p j ≤ q j) (hqN : ∀ᶠ j in atTop, q j < N j)
    (hp : Tendsto (fun j => (p j : ℝ) / (N j : ℝ)) atTop (𝓝 (a : ℝ)))
    (hq : Tendsto (fun j => (q j : ℝ) / (N j : ℝ)) atTop (𝓝 (b : ℝ))) :
    ∃ i l : ℕ → ℕ,
      (∀ᶠ j in atTop, p j ≤ i j ∧ i j ≤ q j) ∧
      (∀ᶠ j in atTop, i j < N j) ∧
      (∀ᶠ j in atTop, l j < N j) ∧
      (∀ᶠ j in atTop, l j < p j ∨ q j < l j) ∧
      Tendsto (fun j => (i j : ℝ) / (N j : ℝ)) atTop (𝓝 (u : ℝ)) ∧
      Tendsto (fun j => (l j : ℝ) / (N j : ℝ)) atTop (𝓝 (t : ℝ)) := by
  classical
  let i : ℕ → ℕ := fun j =>
    if a = u then p j else if u = b then q j else clampedFloorIdx (N j) (u : ℝ)
  let l : ℕ → ℕ := fun j => clampedFloorIdx (N j) (t : ℝ)
  have hNpos : ∀ᶠ j in atTop, 0 < N j := by
    filter_upwards [hN.eventually_ge_atTop 1] with j hj
    omega
  have hpN : ∀ᶠ j in atTop, p j < N j := by
    filter_upwards [hpq, hqN] with j h1 h2
    exact lt_of_le_of_lt h1 h2
  have hlN : ∀ᶠ j in atTop, l j < N j := by
    filter_upwards [hNpos] with j hj
    exact clampedFloorIdx_lt hj _
  have hl : Tendsto (fun j => (l j : ℝ) / (N j : ℝ)) atTop (𝓝 (t : ℝ)) :=
    clampedFloorIdx_ratio hN t.2.1 t.2.2
  have hl_out : ∀ᶠ j in atTop, l j < p j ∨ q j < l j := by
    rcases hout with hta | hbt
    · let δ : ℝ := ((a : ℝ) - (t : ℝ)) / 2
      have htaR : (t : ℝ) < (a : ℝ) := by exact_mod_cast hta
      have hδ : 0 < δ := half_pos (sub_pos.mpr htaR)
      have hL : ∀ᶠ j in atTop, (l j : ℝ) / (N j : ℝ) < (t : ℝ) + δ :=
        hl.eventually (Iio_mem_nhds (by dsimp [δ]; linarith))
      have hP : ∀ᶠ j in atTop, (a : ℝ) - δ < (p j : ℝ) / (N j : ℝ) :=
        hp.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith))
      filter_upwards [hNpos, hL, hP] with j hj hL' hP'
      left
      have hmid : (t : ℝ) + δ = (a : ℝ) - δ := by dsimp [δ]; ring
      have hlt : (l j : ℝ) / (N j : ℝ) < (p j : ℝ) / (N j : ℝ) := by linarith
      have hNreal : 0 < (N j : ℝ) := Nat.cast_pos.mpr hj
      exact_mod_cast (div_lt_div_iff_of_pos_right hNreal).mp hlt
    · let δ : ℝ := ((t : ℝ) - (b : ℝ)) / 2
      have hbtR : (b : ℝ) < (t : ℝ) := by exact_mod_cast hbt
      have hδ : 0 < δ := half_pos (sub_pos.mpr hbtR)
      have hL : ∀ᶠ j in atTop, (t : ℝ) - δ < (l j : ℝ) / (N j : ℝ) :=
        hl.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith))
      have hQ : ∀ᶠ j in atTop, (q j : ℝ) / (N j : ℝ) < (b : ℝ) + δ :=
        hq.eventually (Iio_mem_nhds (by dsimp [δ]; linarith))
      filter_upwards [hNpos, hL, hQ] with j hj hL' hQ'
      right
      have hmid : (t : ℝ) - δ = (b : ℝ) + δ := by dsimp [δ]; ring
      have hlt : (q j : ℝ) / (N j : ℝ) < (l j : ℝ) / (N j : ℝ) := by linarith
      have hNreal : 0 < (N j : ℝ) := Nat.cast_pos.mpr hj
      exact_mod_cast (div_lt_div_iff_of_pos_right hNreal).mp hlt
  by_cases hau_eq : a = u
  · refine ⟨i, l, ?_, ?_, ?_, ?_, ?_, hl⟩
    · filter_upwards [hpq] with j hj
      simp only [i]
      rw [ite_eq_left hau_eq]
      exact ⟨le_rfl, hj⟩
    · filter_upwards [hpN] with j hj
      simp only [i]
      rw [ite_eq_left hau_eq]
      exact hj
    · exact hlN
    · exact hl_out
    · have hfun : (fun j => (i j : ℝ) / (N j : ℝ)) =
          (fun j => (p j : ℝ) / (N j : ℝ)) := by
        funext j
        simp only [i]
        rw [ite_eq_left hau_eq]
      rw [hfun]
      simpa [hau_eq] using hp
  · by_cases hub_eq : u = b
    · refine ⟨i, l, ?_, ?_, ?_, ?_, ?_, hl⟩
      · filter_upwards [hpq] with j hj
        simp only [i]
        rw [ite_eq_right hau_eq, ite_eq_left hub_eq]
        exact ⟨hj, le_rfl⟩
      · filter_upwards [hqN] with j hj
        simp only [i]
        rw [ite_eq_right hau_eq, ite_eq_left hub_eq]
        exact hj
      · exact hlN
      · exact hl_out
      · have hfun : (fun j => (i j : ℝ) / (N j : ℝ)) =
            (fun j => (q j : ℝ) / (N j : ℝ)) := by
          funext j
          simp only [i]
          rw [ite_eq_right hau_eq, ite_eq_left hub_eq]
        rw [hfun]
        simpa [hub_eq] using hq
    · have hau_lt : a < u := lt_of_le_of_ne hau hau_eq
      have hub_lt : u < b := lt_of_le_of_ne hub hub_eq
      have hu_lt_one : u < 1 := lt_trans hub_lt hb1
      have hi : ∀ j, i j = clampedFloorIdx (N j) (u : ℝ) := by
        intro j
        simp only [i]
        rw [ite_eq_right hau_eq, ite_eq_right hub_eq]
      have hiRat : Tendsto (fun j => (i j : ℝ) / (N j : ℝ)) atTop (𝓝 (u : ℝ)) := by
        apply (clampedFloorIdx_ratio hN u.2.1 u.2.2).congr'
        filter_upwards with j
        simp [hi j]
      have hiN : ∀ᶠ j in atTop, i j < N j := by
        filter_upwards [hNpos] with j hj
        rw [hi j]
        exact clampedFloorIdx_lt hj _
      have hi_mem : ∀ᶠ j in atTop, p j ≤ i j ∧ i j ≤ q j := by
        have hp_lt : ∀ᶠ j in atTop, p j < i j := by
          let δ : ℝ := ((u : ℝ) - (a : ℝ)) / 2
          have hau_ltR : (a : ℝ) < (u : ℝ) := by exact_mod_cast hau_lt
          have hδ : 0 < δ := half_pos (sub_pos.mpr hau_ltR)
          have hP : ∀ᶠ j in atTop, (p j : ℝ) / (N j : ℝ) < (u : ℝ) - δ :=
            hp.eventually (Iio_mem_nhds (by dsimp [δ]; linarith))
          have hI : ∀ᶠ j in atTop, (u : ℝ) - δ < (i j : ℝ) / (N j : ℝ) :=
            hiRat.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith))
          filter_upwards [hNpos, hP, hI] with j hj hP' hI'
          have hlt : (p j : ℝ) / (N j : ℝ) < (i j : ℝ) / (N j : ℝ) := by linarith
          have hNreal : 0 < (N j : ℝ) := Nat.cast_pos.mpr hj
          exact_mod_cast (div_lt_div_iff_of_pos_right hNreal).mp hlt
        have hi_lt_q : ∀ᶠ j in atTop, i j < q j := by
          let δ : ℝ := ((b : ℝ) - (u : ℝ)) / 2
          have hub_ltR : (u : ℝ) < (b : ℝ) := by exact_mod_cast hub_lt
          have hδ : 0 < δ := half_pos (sub_pos.mpr hub_ltR)
          have hI : ∀ᶠ j in atTop, (i j : ℝ) / (N j : ℝ) < (u : ℝ) + δ :=
            hiRat.eventually (Iio_mem_nhds (by dsimp [δ]; linarith))
          have hQ : ∀ᶠ j in atTop, (b : ℝ) - δ < (q j : ℝ) / (N j : ℝ) :=
            hq.eventually (Ioi_mem_nhds (by dsimp [δ]; linarith))
          filter_upwards [hNpos, hI, hQ] with j hj hI' hQ'
          have hmid : (u : ℝ) + δ = (b : ℝ) - δ := by dsimp [δ]; ring
          have hlt : (i j : ℝ) / (N j : ℝ) < (q j : ℝ) / (N j : ℝ) := by linarith
          have hNreal : 0 < (N j : ℝ) := Nat.cast_pos.mpr hj
          exact_mod_cast (div_lt_div_iff_of_pos_right hNreal).mp hlt
        filter_upwards [hp_lt, hi_lt_q] with j h1 h2
        exact ⟨h1.le, h2.le⟩
      exact ⟨i, l, hi_mem, hiN, hlN, hl_out, hiRat, hl⟩


private def GoodInterval (d : WordApprox) (a b : I) (θ : ℝ) (j p q : ℕ) : Prop :=
  p ≤ q ∧ q < d.N j ∧ ClosedInterval (wordWalk (d.k j)) (d.N j) p q ∧
    |(p : ℝ) / (d.N j : ℝ) - (a : ℝ)| < θ ∧
    |(q : ℝ) / (d.N j : ℝ) - (b : ℝ)| < θ

private lemma leftLim_zero_eq_zero {f : D 1 ℝ} (hf : RegularExcursion f) :
    Function.leftLim f 0 = 0 := by
  rw [leftLim_eq_of_isBot (f := f) (a := (0 : I)) (fun b => b.2.1), hf.zero]

private lemma leftLim_one_eq_zero {f : D 1 ℝ} (hf : RegularExcursion f) :
    Function.leftLim f 1 = 0 := by
  have hle : Function.leftLim f 1 ≤ 0 := by
    simpa [hf.one] using hf.leftLim_le 1
  have : (𝓝[<] (1 : I)).NeBot := nhdsLT_neBot_of_exists_lt ⟨(0 : I), by simp⟩
  have hlim := (isCadlag f).tendsto_nhdsLT_leftLim (1 : I)
  have hev : ∀ᶠ t in 𝓝[<] (1 : I), (0 : ℝ) ≤ f t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    by_cases h0 : (t : ℝ) = 0
    · have ht0 : t = 0 := Subtype.ext h0
      rw [ht0, hf.zero]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm h0)
      have ht1 : (t : ℝ) < 1 := ht
      exact le_trans (hf.pos t htpos ht1).le (hf.leftLim_le t)
  have hge : 0 ≤ Function.leftLim f 1 := ge_of_tendsto hlim hev
  exact le_antisymm hle hge

private lemma leftLim_ge_of_forall_ge {f : D 1 ℝ} {s t : I} {c : ℝ} (hst : s < t)
    (h : ∀ u : I, s ≤ u → u < t → c ≤ f u) :
    c ≤ Function.leftLim f t := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hst⟩
  have hlim := (isCadlag f).tendsto_nhdsLT_leftLim t
  have hev : ∀ᶠ u in 𝓝[<] t, c ≤ f u := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (s : ℝ) < (t : ℝ) from hst))] with u hu hsu
    exact h u (le_of_lt hsu) hu
  exact ge_of_tendsto hlim hev

private lemma leftLim_gt_of_gt_on_Ioo {f : D 1 ℝ} (hf : RegularExcursion f) {a b : I}
    (hmin : ∀ t : I, a ≤ t → t ≤ b → f a ≤ f t)
    (hstrict : ∀ t : I, a < t → t < b → f a < f t)
    {u : I} (hau : a < u) (hub : u < b) :
    f a < Function.leftLim f u := by
  have hge : f a ≤ Function.leftLim f u :=
    leftLim_ge_of_forall_ge hau (fun v hav hvu => hmin v hav (le_trans (le_of_lt hvu) (le_of_lt hub)))
  rcases eq_or_lt_of_le hge with heq | hlt
  · exfalso
    have hltfu : Function.leftLim f u < f u := by rw [← heq]; exact hstrict u hau hub
    obtain ⟨q, haq, hqu, hfq⟩ := hf.exists_lt_before u hltfu a hau
    have hle : f a ≤ f q := hmin q (le_of_lt haq) (le_trans (le_of_lt hqu) (le_of_lt hub))
    linarith
  · exact hlt

private lemma continuousAt_of_samePoint_min {f : D 1 ℝ} (hf : RegularExcursion f) {a b : I}
    (hab : a < b) (hmin : f a = f b ∧ ∀ t : I, a ≤ t → t ≤ b → f a ≤ f t) :
    ContinuousAt f a ∧ ContinuousAt f b := by
  have hlea : Function.leftLim f a = f a := by
    apply le_antisymm (hf.leftLim_le a)
    by_contra hnot
    have hlt : Function.leftLim f a < f a := lt_of_not_ge hnot
    obtain ⟨q, haq, hqb, hfq⟩ := hf.exists_lt_after a hlt b hab
    exact not_lt_of_ge (hmin.2 q haq.le hqb.le) hfq
  have hleb : Function.leftLim f b = f b := by
    apply le_antisymm (hf.leftLim_le b)
    by_contra hnot
    have hlt : Function.leftLim f b < f b := lt_of_not_ge hnot
    obtain ⟨q, haq, hqb, hfq⟩ := hf.exists_lt_before b hlt a hab
    have hle : f a ≤ f q := hmin.2 q haq.le hqb.le
    have : Function.leftLim f b < f a := by simpa [hmin.1] using hlt
    linarith
  exact ⟨continuousAt_of_leftLim_eq hlea, continuousAt_of_leftLim_eq hleb⟩

private lemma leftLim_eq_of_samePoint_jump {f : D 1 ℝ} (hf : RegularExcursion f) {a b : I}
    (hab : a < b) (h : Function.leftLim f a < f a ∧ f b = Function.leftLim f a ∧
      ∀ t : I, a ≤ t → t < b → Function.leftLim f a < f t) :
    Function.leftLim f b = f b := by
  apply le_antisymm (hf.leftLim_le b)
  by_contra hnot
  have hlt : Function.leftLim f b < f b := lt_of_not_ge hnot
  obtain ⟨q, haq, hqb, hfq⟩ := hf.exists_lt_before b hlt a hab
  have hlt' : Function.leftLim f b < Function.leftLim f a := by
    rw [h.2.1] at hlt
    exact hlt
  have := h.2.2 q haq.le hqb
  linarith

private lemma leftLim_eq_of_sameLoop {f : D 1 ℝ} (hf : RegularExcursion f) {j0 a b : I}
    (hj0a : j0 < a) (hj0b : j0 < b)
    (h4 : ∀ t : I, j0 ≤ t → t < a → Function.leftLim f a ≤ f t)
    (h5 : ∀ t : I, j0 ≤ t → t < b → Function.leftLim f b ≤ f t) :
    Function.leftLim f a = f a ∧ Function.leftLim f b = f b := by
  constructor
  · apply le_antisymm (hf.leftLim_le a)
    by_contra hnot
    have hlt : Function.leftLim f a < f a := lt_of_not_ge hnot
    obtain ⟨q, hjq, hqa, hfq⟩ := hf.exists_lt_before a hlt j0 hj0a
    have := h4 q hjq.le hqa
    linarith
  · apply le_antisymm (hf.leftLim_le b)
    by_contra hnot
    have hlt : Function.leftLim f b < f b := lt_of_not_ge hnot
    obtain ⟨q, hjq, hqb, hfq⟩ := hf.exists_lt_before b hlt j0 hj0b
    have := h5 q hjq.le hqb
    linarith

private lemma clampedFloorIdx_mono {N : ℕ} {x y : ℝ} (hxy : x ≤ y) :
    clampedFloorIdx N x ≤ clampedFloorIdx N y := by
  dsimp [clampedFloorIdx]
  split_ifs with hN
  · exact min_le_min (Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (Nat.cast_nonneg N))) le_rfl
  · exact le_rfl

private lemma clampedFloorIdx_div_le {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : 0 ≤ x) :
    (clampedFloorIdx N x : ℝ) / (N : ℝ) ≤ x := by
  dsimp [clampedFloorIdx]
  rw [ite_eq_left hN]
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmin : (min (⌊(N : ℝ) * x⌋₊) (N - 1) : ℕ) ≤ ⌊(N : ℝ) * x⌋₊ := min_le_left _ _
  have hfloor : ((⌊(N : ℝ) * x⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) * x :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hx)
  have hcast : ((min (⌊(N : ℝ) * x⌋₊) (N - 1) : ℕ) : ℝ) ≤ (N : ℝ) * x :=
    le_trans (by exact_mod_cast hmin) hfloor
  rw [div_le_iff₀ hNreal]
  simpa [mul_comm] using hcast

private lemma exists_last_min (s : Finset ℕ) (hs : s.Nonempty) (w : ℕ → ℤ) :
    ∃ p ∈ s, (∀ i ∈ s, w p ≤ w i) ∧ (∀ i ∈ s, w i = w p → i ≤ p) := by
  obtain ⟨p0, hp0s, hp0min⟩ := Finset.exists_min_image s w hs
  let S : Finset ℕ := s.filter (fun i => w i = w p0)
  have hSne : S.Nonempty := ⟨p0, Finset.mem_filter.mpr ⟨hp0s, rfl⟩⟩
  obtain ⟨p, hpS, hpmax⟩ := Finset.exists_max_image S id hSne
  have hpS' : p ∈ s ∧ w p = w p0 := Finset.mem_filter.mp hpS
  refine ⟨p, hpS'.1, ?_, ?_⟩
  · intro i hi
    have h := hp0min i hi
    have hwp : w p = w p0 := hpS'.2
    linarith
  · intro i hi hwi
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨hi, by rw [hwi, hpS'.2]⟩
    exact hpmax i hiS

private lemma WordApprox.exists_left_conv (d : WordApprox) {s : I}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    ∃ i : ℕ → ℕ, (∀ᶠ j in atTop, i j < d.N j) ∧
      Tendsto (fun j => (i j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)) ∧
      Tendsto (fun j => (wordWalk (d.k j) (i j) : ℝ) / d.r j) atTop
        (𝓝 (Function.leftLim d.f s)) := by
  obtain ⟨p, hpN, _, hp_lt, _, hpRat⟩ := d.exists_ceilSplit hs0 hs1
  have hp_lt' : ∀ᶠ j in atTop, (gridPoint (d.N j) (p j) : ℝ) < (d.sig j s : ℝ) := by
    filter_upwards [hp_lt, d.eventually_pos_N, hpN] with j hlt hj hNj
    rwa [gridPoint_val hj hNj.le]
  refine ⟨p, hpN, hpRat, ?_⟩
  exact d.tendsto_wordWalk_div_left hs0 hpN hpRat hp_lt'

private lemma WordApprox.exists_right_conv (d : WordApprox) {s : I}
    (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    ∃ i : ℕ → ℕ, (∀ᶠ j in atTop, i j < d.N j) ∧
      Tendsto (fun j => (i j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)) ∧
      Tendsto (fun j => (wordWalk (d.k j) (i j) : ℝ) / d.r j) atTop (𝓝 (d.f s)) := by
  obtain ⟨p, _, hp1N, _, hp_ge, hpRat⟩ := d.exists_ceilSplit hs0 hs1
  let i : ℕ → ℕ := fun j => p j + 1
  have hrat : Tendsto (fun j => (i j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)) := by
    have h1 : Tendsto (fun j => (p j : ℝ) / (d.N j : ℝ) + (1 : ℝ) / (d.N j : ℝ))
        atTop (𝓝 (s : ℝ)) := by
      simpa using hpRat.add (tendsto_one_div_of_tendsto_atTop d.hN)
    apply h1.congr'
    filter_upwards [d.eventually_pos_N] with j hj
    have hNreal : (d.N j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
    dsimp [i]
    rw [Nat.cast_add, Nat.cast_one, add_div]
  have hp_ge' : ∀ᶠ j in atTop, (d.sig j s : ℝ) ≤ (gridPoint (d.N j) (i j) : ℝ) := by
    filter_upwards [hp_ge, d.eventually_pos_N, hp1N] with j hge hj hlt
    dsimp [i]
    rwa [gridPoint_val hj hlt.le]
  refine ⟨i, hp1N, hrat, ?_⟩
  exact d.tendsto_wordWalk_div_right hs1 hp1N hrat hp_ge'

private lemma WordApprox.exists_cont_conv (d : WordApprox) {s : I}
    (hcont : ContinuousAt d.f s) :
    ∃ i : ℕ → ℕ, (∀ᶠ j in atTop, i j < d.N j) ∧
      Tendsto (fun j => (i j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)) ∧
      Tendsto (fun j => (wordWalk (d.k j) (i j) : ℝ) / d.r j) atTop (𝓝 (d.f s)) := by
  let i : ℕ → ℕ := fun j => clampedFloorIdx (d.N j) (s : ℝ)
  have hiN : ∀ᶠ j in atTop, i j < d.N j := by
    filter_upwards [d.eventually_pos_N] with j hj
    exact clampedFloorIdx_lt hj _
  have hrat : Tendsto (fun j => (i j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (s : ℝ)) :=
    clampedFloorIdx_ratio d.hN s.2.1 s.2.2
  exact ⟨i, hiN, hrat, d.tendsto_wordWalk_div_of_continuousAt hcont hiN hrat⟩


private lemma eventually_lt_of_tendsto_lt {N : ℕ → ℕ} (hNpos : ∀ᶠ j in atTop, 0 < N j)
    {u v : ℕ → ℕ} {x y : ℝ}
    (hu : Tendsto (fun j => (u j : ℝ) / (N j : ℝ)) atTop (𝓝 x))
    (hv : Tendsto (fun j => (v j : ℝ) / (N j : ℝ)) atTop (𝓝 y)) (hxy : x < y) :
    ∀ᶠ j in atTop, u j < v j := by
  let m : ℝ := (x + y) / 2
  have hx : x < m := by dsimp [m]; linarith
  have hy : m < y := by dsimp [m]; linarith
  have hu' : ∀ᶠ j in atTop, (u j : ℝ) / (N j : ℝ) < m :=
    hu.eventually (Iio_mem_nhds hx)
  have hv' : ∀ᶠ j in atTop, m < (v j : ℝ) / (N j : ℝ) :=
    hv.eventually (Ioi_mem_nhds hy)
  filter_upwards [hNpos, hu', hv'] with j hj hu'' hv''
  have hNreal : 0 < (N j : ℝ) := Nat.cast_pos.mpr hj
  exact_mod_cast (div_lt_div_iff_of_pos_right hNreal).mp (lt_trans hu'' hv'')

private lemma case_samePoint_strict (d : WordApprox) (hf : RegularExcursion d.f)
    {a b : I} (ha0 : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) < 1)
    (hmin : d.f a = d.f b ∧ ∀ t : I, a ≤ t → t ≤ b → d.f a ≤ d.f t)
    (hstrict : ∀ c : I, a < c → c < b → d.f a < d.f c) :
    ∀ θ > 0, ∀ᶠ j in atTop, ∃ p q, GoodInterval d a b θ j p q := by
  intro θ hθ
  let aR : ℝ := (a : ℝ)
  let bR : ℝ := (b : ℝ)
  have haRdef : (a : ℝ) = aR := rfl
  have hbRdef : (b : ℝ) = bR := rfl
  have haR0 : 0 < aR := ha0
  have habR : aR < bR := hab
  have hbR1 : bR < 1 := hb1
  let cR : ℝ := (aR + bR) / 2
  have hacR : aR < cR := by dsimp [cR]; linarith
  have hcbR : cR < bR := by dsimp [cR]; linarith
  have hc0 : 0 ≤ cR := (lt_trans haR0 hacR).le
  have hc1 : cR ≤ 1 := (lt_trans hcbR hbR1).le
  let cI : I := ⟨cR, hc0, hc1⟩
  have hcont := continuousAt_of_samePoint_min hf hab hmin
  let θ0 : ℝ := min (θ / 8) ((bR - aR) / 16)
  have hθ0pos : 0 < θ0 := lt_min (by linarith) (by linarith)
  have hθ0θ : θ0 ≤ θ / 8 := min_le_left _ _
  have hθ0ba : θ0 ≤ (bR - aR) / 16 := min_le_right _ _
  have ha1_lt_c : aR + θ0 < cR := by
    dsimp [cR]; linarith
  have ha1_0 : 0 ≤ aR + θ0 := by linarith
  have ha1_1 : aR + θ0 ≤ 1 := by linarith
  let a1 : I := ⟨aR + θ0, ha1_0, ha1_1⟩
  let t1R : ℝ := (cR + bR) / 2
  have ht1_lo : cR < t1R := by dsimp [t1R]; linarith
  have ht1_hi : t1R < bR := by dsimp [t1R]; linarith
  let t1 : I := ⟨t1R, (lt_trans haR0 (lt_trans hacR ht1_lo)).le, (lt_trans ht1_hi hbR1).le⟩
  have ha1t1 : aR + θ0 ≤ t1R := by linarith
  have ht1_one : t1R ≤ 1 := by linarith
  have hgap1_ex : ∃ κ1 > 0, ∀ u : I, aR + θ0 ≤ (u : ℝ) → (u : ℝ) ≤ t1R → d.f a + κ1 ≤ d.f u := by
    refine exists_uniform_gap_of_lt_leftLim (f := d.f) ha1_0 ha1t1 ht1_one ?_ ?_
    · intro u hu0 hu1
      have hua : a < u := (Subtype.coe_lt_coe).mp (by linarith)
      have hub : u < b := (Subtype.coe_lt_coe).mp (by linarith)
      exact hstrict u hua hub
    · intro u hu0 hu1
      have hua : a < u := (Subtype.coe_lt_coe).mp (by linarith)
      have hub : u < b := (Subtype.coe_lt_coe).mp (by linarith)
      exact leftLim_gt_of_gt_on_Ioo hf hmin.2 hstrict hua hub
  obtain ⟨κ1, hκ1pos, hgap1⟩ := hgap1_ex
  let s2R : ℝ := (aR + cR) / 2
  let t2R : ℝ := bR - θ0
  have hs2_lo : aR < s2R := by dsimp [s2R]; linarith
  have hs2_c : s2R < cR := by dsimp [s2R]; linarith
  have ht2_c : cR < t2R := by
    dsimp [cR, t2R]; linarith
  have ht2_b : t2R < bR := by dsimp [t2R]; linarith
  have hs2_0 : 0 ≤ s2R := (lt_trans haR0 hs2_lo).le
  have ht2_1 : t2R ≤ 1 := (lt_trans ht2_b hbR1).le
  have hs2t2 : s2R ≤ t2R := (lt_trans hs2_c ht2_c).le
  have hgap2_ex : ∃ κ2 > 0, ∀ u : I, s2R ≤ (u : ℝ) → (u : ℝ) ≤ t2R → d.f a + κ2 ≤ d.f u := by
    refine exists_uniform_gap_of_lt_leftLim (f := d.f) hs2_0 hs2t2 ht2_1 ?_ ?_
    · intro u hu0 hu1
      have hua : a < u := (Subtype.coe_lt_coe).mp (by linarith)
      have hub : u < b := (Subtype.coe_lt_coe).mp (by linarith)
      exact hstrict u hua hub
    · intro u hu0 hu1
      have hua : a < u := (Subtype.coe_lt_coe).mp (by linarith)
      have hub : u < b := (Subtype.coe_lt_coe).mp (by linarith)
      exact leftLim_gt_of_gt_on_Ioo hf hmin.2 hstrict hua hub
  obtain ⟨κ2, hκ2pos, hgap2⟩ := hgap2_ex
  let η : ℝ := min κ1 κ2 / 8
  have hηpos : 0 < η := by
    have := lt_min hκ1pos hκ2pos
    dsimp [η]; positivity
  have h2ηκ1 : 2 * η < κ1 / 2 := by
    have h := min_le_left κ1 κ2
    dsimp [η]; linarith
  have h2ηκ2 : 2 * η < κ2 / 2 := by
    have h := min_le_right κ1 κ2
    dsimp [η]; linarith
  have ha_event : ∀ᶠ t in 𝓝 a, d.f t < d.f a + η :=
    hcont.1.tendsto.eventually (Iio_mem_nhds (by linarith))
  rcases Metric.mem_nhds_iff.mp ha_event with ⟨δraw, hδrawpos, hδraw⟩
  let δa : ℝ := min δraw θ0 / 2
  have hδapos : 0 < δa := by
    have := lt_min hδrawpos hθ0pos
    dsimp [δa]; linarith
  have hδaθ0 : δa ≤ θ0 := by
    have := min_le_right δraw θ0
    dsimp [δa]; linarith
  have hδaraw : δa ≤ δraw := by
    have := min_le_left δraw θ0
    dsimp [δa]; linarith
  let θ' : ℝ := min θ0 δa / 2
  have hθ'pos : 0 < θ' := by
    have := lt_min hθ0pos hδapos
    dsimp [θ']; linarith
  have hθ'θ0 : θ' < θ0 := by
    have := min_le_left θ0 δa
    dsimp [θ']; linarith
  have hθ'δa : θ' < δa := by
    have := min_le_right θ0 δa
    dsimp [θ']; linarith
  let t0R : ℝ := aR + (θ' + δa) / 2
  have ht0_gt : aR + θ' < t0R := by dsimp [t0R]; linarith
  have ht0_ltδ : t0R < aR + δa := by dsimp [t0R]; linarith
  have ht0_ltc : t0R < cR := by
    have : aR + δa ≤ cR := by linarith
    linarith
  have ht0_pos : 0 < t0R := by linarith
  have ht0_one : t0R < 1 := lt_trans ht0_ltc (lt_trans hcbR hbR1)
  let t0 : I := ⟨t0R, ht0_pos.le, ht0_one.le⟩
  have hft0 : d.f t0 < d.f a + η := by
    have ha_le_t0 : a ≤ t0 := (Subtype.coe_le_coe).mp (by dsimp [t0, t0R]; linarith)
    have hdist : dist t0 a < δraw := by
      rw [Subtype.dist_eq, Real.dist_eq]
      have hge0 : 0 ≤ (t0 : ℝ) - (a : ℝ) := by linarith
      rw [abs_of_nonneg hge0]
      dsimp [t0, t0R]
      linarith
    exact hδraw (by simpa [Metric.mem_ball] using hdist)
  -- Gap zero for the lower bound on the minimum.
  let g0sR : ℝ := aR + θ' / 2
  let g0tR : ℝ := (2 * bR + cR) / 3
  have hg0s_gt : aR < g0sR := by dsimp [g0sR]; linarith
  have hg0s_lt : g0sR < aR + θ' := by dsimp [g0sR]; linarith
  have hg0t_gt : cR < g0tR := by dsimp [g0tR]; linarith
  have hg0t_lt : g0tR < bR := by dsimp [g0tR]; linarith
  have hg0s_0 : 0 ≤ g0sR := (lt_trans haR0 hg0s_gt).le
  have hg0t_1 : g0tR ≤ 1 := (lt_trans hg0t_lt hbR1).le
  have hg0st : g0sR ≤ g0tR := by linarith
  have hgap0_ex : ∃ κ0 > 0, ∀ u : I, g0sR ≤ (u : ℝ) → (u : ℝ) ≤ g0tR → d.f a + κ0 ≤ d.f u := by
    refine exists_uniform_gap_of_lt_leftLim (f := d.f) hg0s_0 hg0st hg0t_1 ?_ ?_
    · intro u hu0 hu1
      have hua : a < u := (Subtype.coe_lt_coe).mp (by linarith)
      have hub : u < b := (Subtype.coe_lt_coe).mp (by linarith)
      exact hstrict u hua hub
    · intro u hu0 hu1
      have hua : a < u := (Subtype.coe_lt_coe).mp (by linarith)
      have hub : u < b := (Subtype.coe_lt_coe).mp (by linarith)
      exact leftLim_gt_of_gt_on_Ioo hf hmin.2 hstrict hua hub
  obtain ⟨κ0, hκ0pos, hgap0⟩ := hgap0_ex
  -- Inner intervals for the three gap bounds.
  let g0s : I := ⟨g0sR, hg0s_0, (lt_of_le_of_lt hg0st (lt_trans hg0t_lt hbR1)).le⟩
  let g0t : I := ⟨g0tR, hg0s_0.trans hg0st, hg0t_1⟩
  let g0s'R : ℝ := aR + (3 * θ') / 4
  have hg0s'R_0 : 0 ≤ g0s'R := by dsimp [g0s'R]; linarith
  have hg0s'R_1 : g0s'R ≤ 1 := by
    have h := hθ'θ0
    dsimp [g0s'R]
    linarith
  let g0s' : I := ⟨g0s'R, hg0s'R_0, hg0s'R_1⟩
  have hg0_ss' : g0s < g0s' := (Subtype.coe_lt_coe).mp (by dsimp [g0s, g0s', g0sR, g0s'R]; linarith)
  have hg0_tt' : cI < g0t := (Subtype.coe_lt_coe).mp (by dsimp [cI, g0t, cR, g0tR]; linarith)
  have hval0_ev := d.eventually_value_ge (sI := g0s) (tI := g0t) (s'I := g0s') (t'I := cI)
    hg0_ss' hg0_tt' hκ0pos hgap0
  -- Gap one inner interval.
  let a1inR : ℝ := aR + (3 * θ0) / 2
  have ha1in_0 : 0 ≤ a1inR := by dsimp [a1inR]; linarith
  have ha1in_1 : a1inR ≤ 1 := by
    have h := hθ0ba
    dsimp [a1inR]
    linarith
  let a1in : I := ⟨a1inR, ha1in_0, ha1in_1⟩
  have h1ss : a1 < a1in := (Subtype.coe_lt_coe).mp (by dsimp [a1, a1in, a1inR]; linarith)
  have h1tt : cI < t1 := (Subtype.coe_lt_coe).mp (by dsimp [cI, t1, cR, t1R]; linarith)
  have hval1_ev := d.eventually_value_ge (sI := a1) (tI := t1) (s'I := a1in) (t'I := cI)
    h1ss h1tt hκ1pos hgap1
  -- Gap two inner interval.
  let s2inR : ℝ := cR - θ0 / 2
  let t2inR : ℝ := bR - 2 * θ0
  have hs2in_0 : 0 ≤ s2inR := by
    have h := hθ0ba; dsimp [s2inR, cR]; linarith
  have hs2in_1 : s2inR ≤ 1 := by
    have h := hθ0ba
    dsimp [s2inR]
    linarith
  have ht2in_0 : 0 ≤ t2inR := by
    have h := hθ0ba; dsimp [t2inR]; linarith
  have ht2in_1 : t2inR ≤ 1 := by dsimp [t2inR]; linarith
  let s2I : I := ⟨s2R, hs2_0, (lt_trans hs2_c (lt_trans ht2_c (lt_trans ht2_b hbR1))).le⟩
  let t2I : I := ⟨t2R, hs2_0.trans hs2t2, ht2_1⟩
  let s2in : I := ⟨s2inR, hs2in_0, hs2in_1⟩
  let t2in : I := ⟨t2inR, ht2in_0, ht2in_1⟩
  have h2ss : s2I < s2in := (Subtype.coe_lt_coe).mp (by
    have h := hθ0ba; dsimp [s2I, s2in, s2R, s2inR, cR]; linarith)
  have h2tt : t2in < t2I := (Subtype.coe_lt_coe).mp (by dsimp [t2in, t2I, t2inR, t2R]; linarith)
  have hval2_ev := d.eventually_value_ge (sI := s2I) (tI := t2I) (s'I := s2in) (t'I := t2in)
    h2ss h2tt hκ2pos hgap2
  -- Sequences and their limits.
  have hNpos := d.eventually_pos_N
  have hrpos := d.eventually_pos_r
  let Aseq : ℕ → ℕ := fun j => clampedFloorIdx (d.N j) (aR + θ')
  let Cseq : ℕ → ℕ := fun j => clampedFloorIdx (d.N j) cR
  let Lseq : ℕ → ℕ := fun j => clampedFloorIdx (d.N j) (bR - 2 * θ0)
  have haθ'_0 : 0 ≤ aR + θ' := by linarith
  have haθ'_1 : aR + θ' ≤ 1 := by linarith
  have hratA : Tendsto (fun j => (Aseq j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (aR + θ')) :=
    clampedFloorIdx_ratio d.hN haθ'_0 haθ'_1
  have hratC : Tendsto (fun j => (Cseq j : ℝ) / (d.N j : ℝ)) atTop (𝓝 cR) :=
    clampedFloorIdx_ratio d.hN hc0 hc1
  have hb2θ0_0 : 0 ≤ bR - 2 * θ0 := by
    have h := hθ0ba; linarith
  have hb2θ0_1 : bR - 2 * θ0 ≤ 1 := by linarith
  have hratL : Tendsto (fun j => (Lseq j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (bR - 2 * θ0)) :=
    clampedFloorIdx_ratio d.hN hb2θ0_0 hb2θ0_1
  have ht0_posI : (0 : ℝ) < (t0 : ℝ) := by simpa [t0] using ht0_pos
  have ht0_oneI : (t0 : ℝ) < 1 := by simpa [t0] using ht0_one
  obtain ⟨S, hSN, hSrat, hSval⟩ := d.exists_right_conv ht0_posI ht0_oneI
  obtain ⟨R, hRN, hRrat, hRval⟩ := d.exists_cont_conv hcont.2
  have hA_gt : ∀ᶠ j in atTop, aR + (3 * θ') / 4 < (Aseq j : ℝ) / (d.N j : ℝ) :=
    hratA.eventually (Ioi_mem_nhds (by linarith))
  have hC_gt_mid : ∀ᶠ j in atTop,
      (aR + (3 * θ0) / 2 + cR) / 2 < (Cseq j : ℝ) / (d.N j : ℝ) := by
    apply hratC.eventually (Ioi_mem_nhds _)
    have h := hθ0ba
    dsimp [cR]
    linarith
  have hC_low : ∀ᶠ j in atTop, cR - θ0 / 2 < (Cseq j : ℝ) / (d.N j : ℝ) :=
    hratC.eventually (Ioi_mem_nhds (by linarith))
  have hS_in : ∀ᶠ j in atTop, Aseq j ≤ S j ∧ S j ≤ Cseq j := by
    have h1 : ∀ᶠ j in atTop, Aseq j < S j :=
      eventually_lt_of_tendsto_lt hNpos hratA hSrat (by linarith)
    have h2 : ∀ᶠ j in atTop, S j < Cseq j :=
      eventually_lt_of_tendsto_lt hNpos hSrat hratC (by linarith)
    filter_upwards [h1, h2] with j h1' h2'
    exact ⟨h1'.le, h2'.le⟩
  have hSval_lt : ∀ᶠ j in atTop,
      (wordWalk (d.k j) (S j) : ℝ) / d.r j < d.f a + 2 * η :=
    hSval.eventually (Iio_mem_nhds (by linarith [hft0]))
  have hR_gt_mid : ∀ᶠ j in atTop,
      (aR + (3 * θ0) / 2 + bR) / 2 < (R j : ℝ) / (d.N j : ℝ) := by
    apply hRrat.eventually (Ioi_mem_nhds _)
    have h := hθ0ba
    linarith
  have hR_upper : ∀ᶠ j in atTop, (R j : ℝ) / (d.N j : ℝ) < bR + θ :=
    hRrat.eventually (Iio_mem_nhds (by linarith))
  have hRval_lt : ∀ᶠ j in atTop,
      (wordWalk (d.k j) (R j) : ℝ) / d.r j < d.f a + κ0 / 4 := by
    apply hRval.eventually (Iio_mem_nhds _)
    rw [hmin.1]
    linarith
  have hL_low : ∀ᶠ j in atTop, bR - 3 * θ0 < (Lseq j : ℝ) / (d.N j : ℝ) :=
    hratL.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hNpos, hrpos, hA_gt, hC_gt_mid, hC_low, hS_in, hSval_lt,
    hR_gt_mid, hR_upper, hRval_lt, hL_low, hval0_ev, hval1_ev, hval2_ev, hRN] with j
    hNj hrj hAgt hCgt hClow hSin hSvalj hRgt hRup hRvalj hLlow hval0j hval1j hval2j hRNj
  have hNreal : 0 < (d.N j : ℝ) := Nat.cast_pos.mpr hNj
  let A := Aseq j
  let C := Cseq j
  let L := Lseq j
  have hAC : A ≤ C := clampedFloorIdx_mono (by linarith [hθ'θ0, ha1_lt_c])
  have hAN : A < d.N j := clampedFloorIdx_lt hNj _
  have hCN : C < d.N j := clampedFloorIdx_lt hNj _
  have hLN : L < d.N j := clampedFloorIdx_lt hNj _
  let Sf : Finset ℕ := Finset.Icc A C
  have hSfne : Sf.Nonempty := ⟨A, Finset.mem_Icc.mpr ⟨le_rfl, hAC⟩⟩
  obtain ⟨p, hpSf, hpmin, hplast⟩ := exists_last_min Sf hSfne (wordWalk (d.k j))
  rcases Finset.mem_Icc.mp hpSf with ⟨hAp, hpC⟩
  have hpN : p < d.N j := lt_of_le_of_lt hpC hCN
  have hApDiv : (A : ℝ) / (d.N j : ℝ) ≤ (p : ℝ) / (d.N j : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hAp) hNreal.le
  have hpCDiv : (p : ℝ) / (d.N j : ℝ) ≤ (C : ℝ) / (d.N j : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hpC) hNreal.le
  have hCdiv_le : (C : ℝ) / (d.N j : ℝ) ≤ cR := clampedFloorIdx_div_le hNj hc0
  have hp_low0 : d.f a + κ0 / 2 ≤ (wordWalk (d.k j) p : ℝ) / d.r j :=
    hval0j p hpN (by dsimp [g0s', g0s'R]; linarith [hAgt, hApDiv])
      (by dsimp [cI]; linarith [hpCDiv, hCdiv_le])
  have hp_min_S : wordWalk (d.k j) p ≤ wordWalk (d.k j) (S j) :=
    hpmin (S j) (Finset.mem_Icc.mpr hSin)
  have hp_up : (wordWalk (d.k j) p : ℝ) / d.r j < d.f a + 2 * η := by
    have hdivle : (wordWalk (d.k j) p : ℝ) / d.r j ≤
        (wordWalk (d.k j) (S j) : ℝ) / d.r j :=
      div_le_div_of_nonneg_right (by exact_mod_cast hp_min_S) hrj.le
    linarith
  have hp_upper : (p : ℝ) / (d.N j : ℝ) < aR + (3 * θ0) / 2 := by
    by_contra hnot
    have hge : aR + (3 * θ0) / 2 ≤ (p : ℝ) / (d.N j : ℝ) := le_of_not_gt hnot
    have hlow1 := hval1j p hpN (by dsimp [a1in, a1inR]; linarith)
      (by dsimp [cI]; linarith [hpCDiv, hCdiv_le])
    linarith [hp_up, hlow1, h2ηκ1]
  have hp_lt_C : p < C := by
    have hmidgt : aR + (3 * θ0) / 2 < (aR + (3 * θ0) / 2 + cR) / 2 := by
      have h := hθ0ba; dsimp [cR]; linarith
    have hltdiv : (p : ℝ) / (d.N j : ℝ) < (C : ℝ) / (d.N j : ℝ) := by linarith [hCgt]
    exact_mod_cast (div_lt_div_iff_of_pos_right hNreal).mp hltdiv
  have hp_succC : p + 1 ≤ C := by omega
  have hp_succ_mem : p + 1 ∈ Sf := Finset.mem_Icc.mpr ⟨by omega, hp_succC⟩
  have hnext : wordWalk (d.k j) p < wordWalk (d.k j) (p + 1) := by
    have hle := hpmin (p + 1) hp_succ_mem
    by_contra hnot
    have heq : wordWalk (d.k j) (p + 1) = wordWalk (d.k j) p :=
      le_antisymm (le_of_not_gt hnot) hle
    have := hplast (p + 1) hp_succ_mem heq
    omega
  have hRgt_p : p < R j := by
    have hmidgt : aR + (3 * θ0) / 2 < (aR + (3 * θ0) / 2 + bR) / 2 := by
      have h := hθ0ba; linarith
    have hltdiv : (p : ℝ) / (d.N j : ℝ) < (R j : ℝ) / (d.N j : ℝ) := by linarith [hRgt]
    exact_mod_cast (div_lt_div_iff_of_pos_right hNreal).mp hltdiv
  have hRltp_w : wordWalk (d.k j) (R j) < wordWalk (d.k j) p := by
    have hltdiv : (wordWalk (d.k j) (R j) : ℝ) / d.r j <
        (wordWalk (d.k j) p : ℝ) / d.r j := by
      linarith [hRvalj, hp_low0, hκ0pos]
    exact_mod_cast (div_lt_div_iff_of_pos_right hrj).mp hltdiv
  obtain ⟨Q, hQp, hQv, hQmin⟩ :=
    exists_first_hit_eq (wordWalk_step_ge (d.k j)) hnext ⟨R j, hRgt_p, hRltp_w.le⟩
  have hQR : Q ≤ R j := by
    by_contra hnot
    have hRQ : R j < Q := lt_of_not_ge hnot
    have := hQmin (R j) hRgt_p hRQ
    linarith
  have hQN : Q < d.N j := lt_of_le_of_lt hQR hRNj
  have hLQ : L < Q := by
    by_contra hnot
    have hQleL : Q ≤ L := le_of_not_gt hnot
    by_cases hQC : Q ≤ C
    · have hQmem : Q ∈ Sf := Finset.mem_Icc.mpr ⟨le_trans hAp hQp.le, hQC⟩
      have := hplast Q hQmem hQv
      omega
    · have hCQ : C < Q := lt_of_not_ge hQC
      have hCQdiv : (C : ℝ) / (d.N j : ℝ) < (Q : ℝ) / (d.N j : ℝ) :=
        (div_lt_div_iff_of_pos_right hNreal).mpr (by exact_mod_cast hCQ)
      have hQge : cR - θ0 / 2 ≤ (Q : ℝ) / (d.N j : ℝ) := by linarith [hClow, hCQdiv]
      have hQLdiv : (Q : ℝ) / (d.N j : ℝ) ≤ (L : ℝ) / (d.N j : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hQleL) hNreal.le
      have hLdiv_le : (L : ℝ) / (d.N j : ℝ) ≤ bR - 2 * θ0 :=
        clampedFloorIdx_div_le hNj hb2θ0_0
      have hQge_top : (Q : ℝ) / (d.N j : ℝ) ≤ bR - 2 * θ0 := le_trans hQLdiv hLdiv_le
      have hlow2 := hval2j Q (lt_of_le_of_lt hQleL hLN) hQge hQge_top
      have hwQ : (wordWalk (d.k j) Q : ℝ) / d.r j =
          (wordWalk (d.k j) p : ℝ) / d.r j := by rw [hQv]
      linarith [hp_up, hlow2, h2ηκ2, hwQ]
  have hQ_lower : bR - 3 * θ0 < (Q : ℝ) / (d.N j : ℝ) := by
    have hLQdiv : (L : ℝ) / (d.N j : ℝ) < (Q : ℝ) / (d.N j : ℝ) :=
      (div_lt_div_iff_of_pos_right hNreal).mpr (by exact_mod_cast hLQ)
    linarith [hLlow]
  have hQ_upper : (Q : ℝ) / (d.N j : ℝ) < bR + θ := by
    have hdivle : (Q : ℝ) / (d.N j : ℝ) ≤ (R j : ℝ) / (d.N j : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hQR) hNreal.le
    linarith [hRup]
  have hclosed : ClosedInterval (wordWalk (d.k j)) (d.N j) p Q := by
    refine closedInterval_of_min hQp.le hQv.symm ?_
    intro l hpl hlQ
    rcases lt_or_eq_of_le hpl with hlt | heq
    · rcases lt_or_eq_of_le hlQ with hltQ | heqQ
      · exact (hQmin l hlt hltQ).le
      · rw [heqQ, hQv]
    · rw [← heq]
  refine ⟨p, Q, hQp.le, hQN, hclosed, ?_, ?_⟩
  · rw [abs_lt]
    have hlow : aR < (p : ℝ) / (d.N j : ℝ) := by linarith
    have hhigh : (p : ℝ) / (d.N j : ℝ) < aR + θ := by
      have h := hθ0θ
      linarith [hp_upper]
    constructor
    · exact lt_trans (neg_lt_zero.mpr hθ) (sub_pos.mpr hlow)
    · have := sub_lt_sub_right hhigh aR
      simpa using this
  · rw [abs_lt]
    have hlow : bR - θ < (Q : ℝ) / (d.N j : ℝ) := by
      have h := hθ0θ
      linarith [hQ_lower]
    constructor
    · have := sub_lt_sub_right hlow bR
      simpa using this
    · have := sub_lt_sub_right hQ_upper bR
      simpa using this


private lemma isLocalMin_of_Ioo_min {f : D 1 ℝ} {a b c : I} (hac : a < c) (hcb : c < b)
    (hmin : ∀ t : I, a ≤ t → t ≤ b → f a ≤ f t) (hfc : f c = f a) : IsLocalMin f c := by
  have hmem : Set.Ioo a b ∈ 𝓝 c := Ioo_mem_nhds hac hcb
  filter_upwards [hmem] with t ht
  rw [hfc]
  exact hmin t ht.1.le ht.2.le

private lemma exists_lt_left_of_not_localMin {f : D 1 ℝ} {a b : I}
    (hna : ¬ IsLocalMin f a) (hmin : ∀ t : I, a ≤ t → t ≤ b → f a ≤ f t)
    {η : ℝ} (hη : 0 < η) (hηb : η < (b : ℝ) - (a : ℝ)) :
    ∃ a' : I, (a : ℝ) - η < (a' : ℝ) ∧ a' < a ∧ f a' < f a := by
  have hna' : ¬ ∀ᶠ t in 𝓝 a, f a ≤ f t := hna
  have hfreq : ∃ᶠ t in 𝓝 a, f t < f a :=
    (Filter.not_eventually.mp hna').mono (fun t ht => lt_of_not_ge ht)
  have hball : Metric.ball a η ∈ 𝓝 a := Metric.ball_mem_nhds a hη
  rcases (hfreq.and_eventually hball).exists with ⟨t, htf, htball⟩
  have hdist : |(t : ℝ) - (a : ℝ)| < η := by
    simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using htball
  have hta : t < a := by
    by_contra hnot
    have hat : a ≤ t := le_of_not_gt hnot
    have htb : (t : ℝ) ≤ (b : ℝ) := by
      have := (abs_lt.mp hdist).2
      linarith
    have hle := hmin t hat ((Subtype.coe_le_coe).mp htb)
    exact not_lt_of_ge hle htf
  have hleft : (a : ℝ) - η < (t : ℝ) := by
    have := (abs_lt.mp hdist).1
    linarith
  exact ⟨t, hleft, hta, htf⟩

private lemma exists_lt_right_of_not_localMin {f : D 1 ℝ} {a b : I}
    (hnb : ¬ IsLocalMin f b) (hmin : ∀ t : I, a ≤ t → t ≤ b → f a ≤ f t)
    (hfb : f b = f a) {η : ℝ} (hη : 0 < η) (hηab : η < (b : ℝ) - (a : ℝ)) :
    ∃ b' : I, b < b' ∧ (b' : ℝ) < (b : ℝ) + η ∧ f b' < f b := by
  have hnb' : ¬ ∀ᶠ t in 𝓝 b, f b ≤ f t := hnb
  have hfreq : ∃ᶠ t in 𝓝 b, f t < f b :=
    (Filter.not_eventually.mp hnb').mono (fun t ht => lt_of_not_ge ht)
  have hball : Metric.ball b η ∈ 𝓝 b := Metric.ball_mem_nhds b hη
  rcases (hfreq.and_eventually hball).exists with ⟨t, htf, htball⟩
  have hdist : |(t : ℝ) - (b : ℝ)| < η := by
    simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using htball
  have hbt : b < t := by
    by_contra hnot
    have htb : t ≤ b := le_of_not_gt hnot
    have hta : (a : ℝ) ≤ (t : ℝ) := by
      have := (abs_lt.mp hdist).1
      linarith
    have hle := hmin t ((Subtype.coe_le_coe).mp hta) htb
    rw [← hfb] at hle
    exact not_lt_of_ge hle htf
  have hright : (t : ℝ) < (b : ℝ) + η := by
    have := (abs_lt.mp hdist).2
    linarith
  exact ⟨t, hbt, hright, htf⟩

private lemma case_samePoint_repeated (d : WordApprox) (hf : RegularExcursion d.f)
    {a b c : I} (ha0 : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) < 1)
    (hac : a < c) (hcb : c < b) (hfc : d.f c = d.f a)
    (hmin : d.f a = d.f b ∧ ∀ t : I, a ≤ t → t ≤ b → d.f a ≤ d.f t) :
    ∀ θ > 0, ∀ᶠ j in atTop, ∃ p q, GoodInterval d a b θ j p q := by
  intro θ hθ
  let aR : ℝ := (a : ℝ)
  let bR : ℝ := (b : ℝ)
  have haRdef : (a : ℝ) = aR := rfl
  have hbRdef : (b : ℝ) = bR := rfl
  have habR : aR < bR := hab
  have hbR1 : bR < 1 := hb1
  let cR : ℝ := (c : ℝ)
  have hacR : aR < cR := hac
  have hcbR : cR < bR := hcb
  have hc1 : cR ≤ 1 := (lt_trans hcbR hbR1).le
  have hc0 : 0 ≤ cR := (lt_trans ha0 hacR).le
  let cI : I := ⟨cR, hc0, hc1⟩
  have hcont := continuousAt_of_samePoint_min hf hab hmin
  have hcloc : IsLocalMin d.f c := isLocalMin_of_Ioo_min hac hcb hmin.2 hfc
  have hc_lt1 : c < 1 := lt_trans hcb hb1
  have hna : ¬ IsLocalMin d.f a := fun h =>
    hf.localMin_ne a c ha0 hac hc_lt1 h hcloc hfc.symm
  have hnb : ¬ IsLocalMin d.f b := fun h =>
    hf.localMin_ne c b (lt_trans ha0 hac) hcb hb1 hcloc h (by rw [hfc, hmin.1])
  let θ0 : ℝ := min (θ / 8) (min ((bR - aR) / 16) (min ((1 - bR) / 4) (min (aR / 4) (min ((cR - aR) / 4) ((bR - cR) / 4)))))
  have hθ0pos : 0 < θ0 := by
    have h1 : 0 < θ / 8 := by linarith
    have h2 : 0 < (bR - aR) / 16 := by linarith
    have h3 : 0 < (1 - bR) / 4 := by linarith
    have h4 : 0 < aR / 4 := by linarith
    have h5 : 0 < (cR - aR) / 4 := by linarith
    have h6 : 0 < (bR - cR) / 4 := by linarith
    dsimp [θ0]; positivity
  have hθ0θ : θ0 ≤ θ / 8 := min_le_left _ _
  have hθ0r1 : θ0 ≤ min ((bR - aR) / 16) (min ((1 - bR) / 4) (min (aR / 4) (min ((cR - aR) / 4) ((bR - cR) / 4)))) :=
    min_le_right _ _
  have hθ0ba : θ0 ≤ (bR - aR) / 16 := le_trans hθ0r1 (min_le_left _ _)
  have hθ0r2 : θ0 ≤ min ((1 - bR) / 4) (min (aR / 4) (min ((cR - aR) / 4) ((bR - cR) / 4))) :=
    le_trans hθ0r1 (min_le_right _ _)
  have hθ0one : θ0 ≤ (1 - bR) / 4 := le_trans hθ0r2 (min_le_left _ _)
  have hθ0r3 : θ0 ≤ min (aR / 4) (min ((cR - aR) / 4) ((bR - cR) / 4)) :=
    le_trans hθ0r2 (min_le_right _ _)
  have hθ0a : θ0 ≤ aR / 4 := le_trans hθ0r3 (min_le_left _ _)
  have hθ0r4 : θ0 ≤ min ((cR - aR) / 4) ((bR - cR) / 4) :=
    le_trans hθ0r3 (min_le_right _ _)
  have hθ0c : θ0 ≤ (cR - aR) / 4 := le_trans hθ0r4 (min_le_left _ _)
  have hθ0bc : θ0 ≤ (bR - cR) / 4 := le_trans hθ0r4 (min_le_right _ _)
  -- A point just to the right of `b` with a lower value.
  obtain ⟨b', hbb', hb'1, hb'val⟩ :=
    exists_lt_right_of_not_localMin hnb hmin.2 hmin.1.symm hθ0pos (by linarith)
  have hb'_lt1 : (b' : ℝ) < 1 := by linarith [hθ0one]
  -- A neighborhood to the left of `a` where `f` stays above `c0`.
  let c0 : ℝ := (d.f b' + d.f a) / 2
  have hfb'c0 : d.f b' < c0 := by dsimp [c0]; linarith
  have hc0fa : c0 < d.f a := by dsimp [c0]; linarith
  let c0' : ℝ := (d.f a + c0) / 2
  have hc0'fa : c0' < d.f a := by dsimp [c0']; linarith
  have hc0'c0 : c0 < c0' := by dsimp [c0']; linarith
  have ha_event : ∀ᶠ t in 𝓝 a, c0' < d.f t :=
    hcont.1.tendsto.eventually (Ioi_mem_nhds hc0'fa)
  rcases Metric.mem_nhds_iff.mp ha_event with ⟨δraw, hδrawpos, hδraw⟩
  let δ : ℝ := min δraw θ0 / 2
  have hδpos : 0 < δ := by
    have := lt_min hδrawpos hθ0pos
    dsimp [δ]; linarith
  have hδ_le_raw : δ ≤ δraw := by
    have := min_le_left δraw θ0
    dsimp [δ]; linarith
  have hδθ0 : δ ≤ θ0 := by
    have := min_le_right δraw θ0
    dsimp [δ]; linarith
  obtain ⟨a', ha'_gt, ha'_lt, ha'_val⟩ :=
    exists_lt_left_of_not_localMin hna hmin.2 (by linarith : 0 < δ / 4) (by linarith)
  have ha'_0 : (0 : ℝ) < (a' : ℝ) := by
    have := hθ0a
    linarith
  have ha'_1 : (a' : ℝ) < 1 := by
    have h1 : (a' : ℝ) < (b : ℝ) := (Subtype.coe_lt_coe).mpr (lt_trans ha'_lt hab)
    linarith
  have ha'_mem : a' ∈ Metric.ball a δraw := by
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have ha'_ltR : (a' : ℝ) < (a : ℝ) := (Subtype.coe_lt_coe).mpr ha'_lt
    have hnonpos : (a' : ℝ) - (a : ℝ) ≤ 0 := by linarith
    rw [abs_of_nonpos hnonpos]
    have ha'_gt' := ha'_gt
    have hδle := hδ_le_raw
    linarith
  have ha'_above : c0' < d.f a' := hδraw ha'_mem
  obtain ⟨ℓ, hℓ_gt, hℓ_lt⟩ := exists_between ha'_val
  have hℓ_c0 : c0 < ℓ := lt_trans hc0'c0 (lt_trans ha'_above hℓ_gt)
  have hfaℓ : 0 < d.f a - ℓ := sub_pos.mpr hℓ_lt
  -- The cutoff and the last position below the level.
  let Cseq : ℕ → ℕ := fun j => clampedFloorIdx (d.N j) cR
  have hratC : Tendsto (fun j => (Cseq j : ℝ) / (d.N j : ℝ)) atTop (𝓝 cR) :=
    clampedFloorIdx_ratio d.hN hc0 hc1
  have hNpos := d.eventually_pos_N
  have hrpos := d.eventually_pos_r
  obtain ⟨S, hSN, hSrat, hSval⟩ := d.exists_right_conv ha'_0 ha'_1
  -- Convergence near b'.
  have hb'_0 : 0 < (b' : ℝ) := by
    have h1 : (a : ℝ) < (b' : ℝ) := (Subtype.coe_lt_coe).mpr (lt_trans hab hbb')
    linarith
  obtain ⟨R, hRN, hRrat, hRval⟩ := d.exists_right_conv hb'_0 hb'_lt1
  -- Gap upper bounds for positions away from `a`.
  have hgap_top : ∀ u : I, a ≤ u → u ≤ b → ℓ + (d.f a - ℓ) ≤ d.f u := by
    intro u hu0 hu1
    have := hmin.2 u hu0 hu1
    linarith
  let aupperR : ℝ := aR + θ0
  have hau_gt : (a : ℝ) < aupperR := by dsimp [aupperR, aR]; linarith
  have hau_c : aupperR < cR := by have := hθ0ba; dsimp [aupperR, cR]; linarith
  let aUp : I := ⟨aupperR, (lt_trans ha0 hau_gt).le, (lt_trans hau_c (lt_trans hcbR hbR1)).le⟩
  have ha_aUp : a < aUp := (Subtype.coe_lt_coe).mp (by dsimp [aUp, aupperR]; linarith)
  have hc_b : cI < b := (Subtype.coe_lt_coe).mp (by dsimp [cI, cR]; linarith)
  have hUp : ∀ᶠ j in atTop, ∀ i : ℕ, i < d.N j →
      (aUp : ℝ) ≤ (i : ℝ) / (d.N j : ℝ) → (i : ℝ) / (d.N j : ℝ) ≤ (cI : ℝ) →
      ℓ + (d.f a - ℓ) / 2 ≤ (wordWalk (d.k j) i : ℝ) / d.r j := by
    have := d.eventually_value_ge (sI := a) (tI := b) (s'I := aUp) (t'I := cI)
      ha_aUp hc_b hfaℓ hgap_top
    simpa using this
  -- Lower gap near `a` for the value at the last position.
  let gsR : ℝ := aR - δ / 2
  let gtR : ℝ := bR - θ0
  let psR : ℝ := aR - δ / 4
  let ptR : ℝ := aR + θ0
  have hgs0 : 0 ≤ gsR := by
    have := hθ0a
    dsimp [gsR]
    linarith
  have hgs1 : gsR ≤ 1 := by
    have := hθ0ba
    dsimp [gsR]
    linarith
  have hgt0 : 0 ≤ gtR := by
    have := hθ0ba
    dsimp [gtR]
    linarith
  have hgt1 : gtR ≤ 1 := by
    have := hθ0ba
    dsimp [gtR]
    linarith
  have hgs_gt : gsR < gtR := by
    have := hθ0ba
    dsimp [gsR, gtR]
    linarith
  have hps0 : 0 ≤ psR := by
    have := hθ0a
    dsimp [psR]
    linarith
  have hps1 : psR ≤ 1 := by
    have := hθ0ba
    dsimp [psR]
    linarith
  have hpt0 : 0 ≤ ptR := by
    dsimp [ptR]
    linarith
  have hpt1 : ptR ≤ 1 := by
    have := hθ0ba
    dsimp [ptR]
    linarith
  let gS : I := ⟨gsR, hgs0, hgs1⟩
  let gT : I := ⟨gtR, hgt0, hgt1⟩
  let pS : I := ⟨psR, hps0, hps1⟩
  let pT : I := ⟨ptR, hpt0, hpt1⟩
  have hgS_gt : gS < gT := (Subtype.coe_lt_coe).mp (by dsimp [gS, gT, gsR, gtR]; linarith)
  have hgS_pS : gS < pS := (Subtype.coe_lt_coe).mp (by dsimp [gS, pS, gsR, psR]; linarith)
  have hpT_gT : pT < gT := (Subtype.coe_lt_coe).mp (by
    have := hθ0ba
    dsimp [pT, gT, ptR, gtR]
    linarith)
  let κ0 : ℝ := c0' - c0
  have hκ0pos : 0 < κ0 := by dsimp [κ0]; linarith
  have hgapv : ∀ u : I, gS ≤ u → u ≤ gT → c0 + κ0 ≤ d.f u := by
    intro u hu0 hu1
    have hu0R : gsR ≤ (u : ℝ) := hu0
    have hu1R : (u : ℝ) ≤ gtR := hu1
    by_cases hua : u < a
    · have huaR : (u : ℝ) < (a : ℝ) := (Subtype.coe_lt_coe).mpr hua
      have hmem : u ∈ Metric.ball a δraw := by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
        have hnonpos : (u : ℝ) - (a : ℝ) ≤ 0 := by linarith
        rw [abs_of_nonpos hnonpos]
        dsimp [gsR] at hu0R
        have hδrawle := hδ_le_raw; linarith [huaR, hu0R, hδrawle]
      have hupper := hδraw hmem
      dsimp [κ0, c0', c0] at *
      linarith
    · have hua' : a ≤ u := le_of_not_gt hua
      have hub : u ≤ b := by
        have hubR : (u : ℝ) ≤ (b : ℝ) := by
          rw [hbRdef]
          linarith
        exact (Subtype.coe_le_coe).mp hubR
      have := hmin.2 u hua' hub
      dsimp [κ0, c0', c0] at *
      linarith
  have hvalV_ev := d.eventually_value_ge (sI := gS) (tI := gT) (s'I := pS) (t'I := pT)
    hgS_pS hpT_gT hκ0pos hgapv
  -- Lower gap near `b` after the cutoff `c`.
  let qGsR : ℝ := cR - θ0 / 2
  let qGtR : ℝ := bR - θ0
  let qIsR : ℝ := cR - θ0 / 4
  let qItR : ℝ := bR - 2 * θ0
  have hqGs0 : 0 ≤ qGsR := by have := hθ0ba; dsimp [qGsR, cR]; linarith
  have hqGs1 : qGsR ≤ 1 := by have := hθ0ba; dsimp [qGsR, cR]; linarith
  have hqGt0 : 0 ≤ qGtR := by have := hθ0ba; dsimp [qGtR]; linarith
  have hqGt1 : qGtR ≤ 1 := by have := hθ0ba; dsimp [qGtR]; linarith
  have hqGs_gt : qGsR < qGtR := by have := hθ0ba; dsimp [qGsR, qGtR, cR]; linarith
  have hqIs0 : 0 ≤ qIsR := by have := hθ0ba; dsimp [qIsR, cR]; linarith
  have hqIs1 : qIsR ≤ 1 := by have := hθ0ba; dsimp [qIsR, cR]; linarith
  have hqIt0 : 0 ≤ qItR := by have := hθ0ba; dsimp [qItR]; linarith
  have hqIt1 : qItR ≤ 1 := by have := hθ0ba; dsimp [qItR]; linarith
  have hqIt_lt_one : qItR < bR - θ0 := by dsimp [qItR]; linarith
  have hqGs_qIs : qGsR < qIsR := by dsimp [qGsR, qIsR]; linarith
  let qGS : I := ⟨qGsR, hqGs0, hqGs1⟩
  let qGT : I := ⟨qGtR, hqGt0, hqGt1⟩
  let qIS : I := ⟨qIsR, hqIs0, hqIs1⟩
  let qIT : I := ⟨qItR, hqIt0, hqIt1⟩
  have hqGS_qGT : qGS < qGT := (Subtype.coe_lt_coe).mp (by dsimp [qGS, qGT, qGsR, qGtR]; linarith)
  have hqGS_qIS : qGS < qIS := (Subtype.coe_lt_coe).mp (by dsimp [qGS, qIS, qGsR, qIsR]; linarith)
  have hqIT_qGT : qIT < qGT := (Subtype.coe_lt_coe).mp (by
    dsimp [qIT, qGT, qItR, qGtR]; linarith)
  have hgapQ : ∀ u : I, qGS ≤ u → u ≤ qGT → ℓ + (d.f a - ℓ) ≤ d.f u := by
    intro u hu0 hu1
    have hu0R : (a : ℝ) ≤ (u : ℝ) := by
      change aR ≤ (u : ℝ)
      have hsub : qGS ≤ u := hu0
      have hreal : (qGS : ℝ) ≤ (u : ℝ) := (Subtype.coe_le_coe).mpr hsub
      have hun : cR - θ0 / 2 ≤ (u : ℝ) := by
        have hh := hreal
        dsimp [qGS, qGsR] at hh
        exact hh
      have hc := hθ0c
      have hca := hacR
      linarith
    have hu1R : (u : ℝ) ≤ (b : ℝ) := by
      change (u : ℝ) ≤ bR
      have hsub : u ≤ qGT := hu1
      have hreal : (u : ℝ) ≤ (qGT : ℝ) := (Subtype.coe_le_coe).mpr hsub
      have hun : (u : ℝ) ≤ bR - θ0 := by
        have hh := hreal
        dsimp [qGT, qGtR] at hh
        exact hh
      have hp := hθ0pos
      linarith
    have := hmin.2 u ((Subtype.coe_le_coe).mp hu0R) ((Subtype.coe_le_coe).mp hu1R)
    linarith
  have hvalQ_ev := d.eventually_value_ge (sI := qGS) (tI := qGT) (s'I := qIS) (t'I := qIT)
    hqGS_qIS hqIT_qGT hfaℓ hgapQ
  -- Sequences and events.
  let Lseq : ℕ → ℕ := fun j => clampedFloorIdx (d.N j) (bR - 2 * θ0)
  have hb2θ0_0 : 0 ≤ bR - 2 * θ0 := by have := hθ0ba; linarith
  have hb2θ0_1 : bR - 2 * θ0 ≤ 1 := by linarith
  have hratL : Tendsto (fun j => (Lseq j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (bR - 2 * θ0)) :=
    clampedFloorIdx_ratio d.hN hb2θ0_0 hb2θ0_1
  have hS_le_lev : ∀ᶠ j in atTop, (wordWalk (d.k j) (S j) : ℝ) / d.r j < ℓ :=
    hSval.eventually (Iio_mem_nhds hℓ_gt)
  have hS_lt_M : ∀ᶠ j in atTop, S j < Cseq j := by
    have ha'_lt_c : (a' : ℝ) < cR := lt_trans ((Subtype.coe_lt_coe).mpr ha'_lt) hacR
    exact eventually_lt_of_tendsto_lt hNpos hSrat hratC ha'_lt_c
  have hS_gt_ps : ∀ᶠ j in atTop, psR < (S j : ℝ) / (d.N j : ℝ) := by
    have hlt : psR < (a' : ℝ) := by dsimp [psR]; linarith
    exact hSrat.eventually (Ioi_mem_nhds hlt)
  have hM_gt_mid : ∀ᶠ j in atTop,
      (aupperR + cR) / 2 < (Cseq j : ℝ) / (d.N j : ℝ) := by
    apply hratC.eventually (Ioi_mem_nhds _)
    dsimp [aupperR]
    have := hθ0ba
    linarith
  have hM_low : ∀ᶠ j in atTop, cR - θ0 / 4 < (Cseq j : ℝ) / (d.N j : ℝ) :=
    hratC.eventually (Ioi_mem_nhds (by linarith))
  have hL_low : ∀ᶠ j in atTop, bR - 3 * θ0 < (Lseq j : ℝ) / (d.N j : ℝ) :=
    hratL.eventually (Ioi_mem_nhds (by linarith))
  have hR_gt : ∀ᶠ j in atTop, (aupperR + bR) / 2 < (R j : ℝ) / (d.N j : ℝ) := by
    apply hRrat.eventually (Ioi_mem_nhds _)
    have hθ := hθ0ba
    have hbbR : bR < (b' : ℝ) := (Subtype.coe_lt_coe).mpr hbb'
    dsimp [aupperR]
    linarith
  have hRval_lt : ∀ᶠ j in atTop, (wordWalk (d.k j) (R j) : ℝ) / d.r j < c0 :=
    hRval.eventually (Iio_mem_nhds hfb'c0)
  have hR_upper : ∀ᶠ j in atTop, (R j : ℝ) / (d.N j : ℝ) < bR + θ := by
    apply hRrat.eventually (Iio_mem_nhds _)
    have hb'up : (b' : ℝ) < bR + θ := by
      rw [← hbRdef]
      linarith [hb'1, hθ0θ]
    exact hb'up
  filter_upwards [hNpos, hrpos, hS_le_lev, hS_lt_M, hS_gt_ps, hM_gt_mid, hM_low,
    hL_low, hR_gt, hRval_lt, hR_upper, hUp, hvalV_ev, hvalQ_ev, hRN] with j
    hNj hrj hSlev hSltM hSgtps hMmid hMlow hLlow hRgt hRvalj hRup hUpj hvalVj hvalQj hRNj
  have hNreal : 0 < (d.N j : ℝ) := Nat.cast_pos.mpr hNj
  let M := Cseq j
  let L := Lseq j
  let lev : ℤ := ⌊d.r j * ℓ⌋
  let Tint : Finset ℕ := (Finset.Icc 0 M).filter (fun i => wordWalk (d.k j) i ≤ lev)
  have hS_lev : wordWalk (d.k j) (S j) ≤ lev := by
    have hlt : (wordWalk (d.k j) (S j) : ℝ) < d.r j * ℓ := by
      have := (div_lt_iff₀ hrj).mp hSlev
      linarith
    exact Int.le_floor.mpr hlt.le
  have hS_mem_T : S j ∈ Tint := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hSltM.le⟩, hS_lev⟩
  have hTne : Tint.Nonempty := ⟨S j, hS_mem_T⟩
  obtain ⟨P, hPT, hPmax⟩ := Finset.exists_max_image Tint id hTne
  have hPT' := Finset.mem_filter.mp hPT
  have hPM : P ≤ M := (Finset.mem_Icc.mp hPT'.1).2
  have hPlev : wordWalk (d.k j) P ≤ lev := hPT'.2
  have hPN : P < d.N j := lt_of_le_of_lt hPM (clampedFloorIdx_lt hNj _)
  have hPle_Mdiv : (P : ℝ) / (d.N j : ℝ) ≤ cR := by
    have h1 : (P : ℝ) / (d.N j : ℝ) ≤ (M : ℝ) / (d.N j : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hPM) hNreal.le
    have h2 := clampedFloorIdx_div_le hNj hc0
    linarith
  have hP_lower : (P : ℝ) / (d.N j : ℝ) < aupperR := by
    by_contra hnot
    have hge : aupperR ≤ (P : ℝ) / (d.N j : ℝ) := le_of_not_gt hnot
    have hup := hUpj P hPN (by dsimp [aUp]; linarith) (by dsimp [cI]; linarith [hPle_Mdiv])
    have hplev : (wordWalk (d.k j) P : ℝ) / d.r j ≤ ℓ := by
      have hle : (wordWalk (d.k j) P : ℝ) ≤ d.r j * ℓ := by
        have := Int.le_floor.mp hPlev
        linarith
      exact (div_le_iff₀ hrj).mpr (by simpa [mul_comm] using hle)
    linarith
  have hP_ge_ps : psR < (P : ℝ) / (d.N j : ℝ) := by
    have hdivle : (S j : ℝ) / (d.N j : ℝ) ≤ (P : ℝ) / (d.N j : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hPmax (S j) hS_mem_T) hNreal.le
    linarith
  have hP_lt_M : P < M := by
    have hmidgt : aupperR < (aupperR + cR) / 2 := by
      have := hθ0ba; dsimp [aupperR, cR]; linarith
    have hltdiv : (P : ℝ) / (d.N j : ℝ) < (M : ℝ) / (d.N j : ℝ) := by linarith [hMmid]
    exact_mod_cast (div_lt_div_iff_of_pos_right hNreal).mp hltdiv
  have hPsucc_le_M : P + 1 ≤ M := by omega
  have hPnext_lev : lev < wordWalk (d.k j) (P + 1) := by
    by_contra hnot
    have hle : wordWalk (d.k j) (P + 1) ≤ lev := le_of_not_gt hnot
    have hmem : P + 1 ∈ Tint := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hPsucc_le_M⟩, hle⟩
    have hleP : P + 1 ≤ P := by simpa using hPmax (P + 1) hmem
    omega
  have hnext : wordWalk (d.k j) P < wordWalk (d.k j) (P + 1) := by omega
  have hV_low : c0 + κ0 / 2 ≤ (wordWalk (d.k j) P : ℝ) / d.r j := by
    have hps : (pS : ℝ) ≤ (P : ℝ) / (d.N j : ℝ) := by
      dsimp [pS, psR]
      exact hP_ge_ps.le
    have hpu : (P : ℝ) / (d.N j : ℝ) ≤ (pT : ℝ) := by
      dsimp [pT, ptR, aupperR]
      exact hP_lower.le
    exact hvalVj P hPN hps hpu
  have hR_gt_P : P < R j := by
    have hmidgt : aupperR < (aupperR + bR) / 2 := by
      have := hθ0ba; dsimp [aupperR, cR, bR]; linarith
    have hltdiv : (P : ℝ) / (d.N j : ℝ) < (R j : ℝ) / (d.N j : ℝ) := by linarith [hRgt]
    exact_mod_cast (div_lt_div_iff_of_pos_right hNreal).mp hltdiv
  have hRltV : wordWalk (d.k j) (R j) < wordWalk (d.k j) P := by
    have hltdiv : (wordWalk (d.k j) (R j) : ℝ) / d.r j <
        (wordWalk (d.k j) P : ℝ) / d.r j := by linarith [hRvalj, hV_low, hfb'c0]
    exact_mod_cast (div_lt_div_iff_of_pos_right hrj).mp hltdiv
  obtain ⟨Q, hQP, hQV, hQmin⟩ :=
    exists_first_hit_eq (wordWalk_step_ge (d.k j)) hnext
      ⟨R j, hR_gt_P, hRltV.le⟩
  have hQR : Q ≤ R j := by
    by_contra hnot
    have hRQ : R j < Q := lt_of_not_ge hnot
    have := hQmin (R j) hR_gt_P hRQ
    linarith
  have hQN : Q < d.N j := lt_of_le_of_lt hQR hRNj
  have hLQ : L < Q := by
    by_contra hnot
    have hQleL : Q ≤ L := le_of_not_gt hnot
    by_cases hQM : Q ≤ M
    · have hQmem : Q ∈ Tint := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hQM⟩, ?_⟩
        rw [hQV]
        exact hPlev
      have hleP : Q ≤ P := by simpa using hPmax Q hQmem
      omega
    · have hMQ : M < Q := lt_of_not_ge hQM
      have hMQdiv : (M : ℝ) / (d.N j : ℝ) < (Q : ℝ) / (d.N j : ℝ) :=
        (div_lt_div_iff_of_pos_right hNreal).mpr (by exact_mod_cast hMQ)
      have hQ_low_in : (qIS : ℝ) ≤ (Q : ℝ) / (d.N j : ℝ) := by
        dsimp [qIS, qIsR]; linarith
      have hQLdiv : (Q : ℝ) / (d.N j : ℝ) ≤ (L : ℝ) / (d.N j : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hQleL) hNreal.le
      have hLdiv_le : (L : ℝ) / (d.N j : ℝ) ≤ bR - 2 * θ0 :=
        clampedFloorIdx_div_le hNj hb2θ0_0
      have hQ_high_in : (Q : ℝ) / (d.N j : ℝ) ≤ (qIT : ℝ) := by
        dsimp [qIT, qItR]; linarith
      have hlowQ := hvalQj Q hQN hQ_low_in hQ_high_in
      have hVupp : (wordWalk (d.k j) P : ℝ) / d.r j ≤ ℓ := by
        have hle : (wordWalk (d.k j) P : ℝ) ≤ d.r j * ℓ := Int.le_floor.mp hPlev
        exact (div_le_iff₀ hrj).mpr (by simpa [mul_comm] using hle)
      have hwQ : (wordWalk (d.k j) Q : ℝ) / d.r j =
          (wordWalk (d.k j) P : ℝ) / d.r j := by rw [hQV]
      linarith [hfaℓ, hlowQ, hVupp, hwQ]
  have hQ_lower : bR - 3 * θ0 < (Q : ℝ) / (d.N j : ℝ) := by
    have hLQdiv : (L : ℝ) / (d.N j : ℝ) < (Q : ℝ) / (d.N j : ℝ) :=
      (div_lt_div_iff_of_pos_right hNreal).mpr (by exact_mod_cast hLQ)
    linarith [hLlow]
  have hQ_upper : (Q : ℝ) / (d.N j : ℝ) < bR + θ := by
    have hdivle : (Q : ℝ) / (d.N j : ℝ) ≤ (R j : ℝ) / (d.N j : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hQR) hNreal.le
    linarith [hRup]
  have hclosed : ClosedInterval (wordWalk (d.k j)) (d.N j) P Q := by
    refine closedInterval_of_min hQP.le hQV.symm ?_
    intro l hPl hlQ
    rcases eq_or_lt_of_le hPl with heq | hlt
    · rw [← heq]
    · rcases eq_or_lt_of_le hlQ with heqQ | hltQ
      · rw [heqQ, hQV]
      · exact (hQmin l hlt hltQ).le
  refine ⟨P, Q, hQP.le, hQN, hclosed, ?_, ?_⟩
  · rw [abs_lt]
    have hlow : aR - θ < (P : ℝ) / (d.N j : ℝ) := by
      have hps : aR - δ / 4 < (P : ℝ) / (d.N j : ℝ) := by simpa [psR] using hP_ge_ps
      have hstep : aR - θ < aR - δ / 4 := by
        have h1 : δ / 4 ≤ θ / 32 := by linarith only [hδθ0, hθ0θ]
        linarith only [h1, hθ]
      exact lt_trans hstep hps
    have hhigh : (P : ℝ) / (d.N j : ℝ) < aR + θ := by
      have hPup : (P : ℝ) / (d.N j : ℝ) < aR + θ0 := by simpa [aupperR] using hP_lower
      have hstep : aR + θ0 ≤ aR + θ := by linarith only [hθ0θ, hθ]
      exact lt_of_lt_of_le hPup hstep
    constructor
    · have := sub_lt_sub_right hlow aR
      simpa using this
    · have := sub_lt_sub_right hhigh aR
      simpa using this
  · rw [abs_lt]
    have hlow : bR - θ < (Q : ℝ) / (d.N j : ℝ) := by
      have h := hθ0θ
      linarith [hQ_lower]
    have hhigh : (Q : ℝ) / (d.N j : ℝ) < bR + θ := hQ_upper
    constructor
    · have := sub_lt_sub_right hlow bR
      simpa using this
    · have := sub_lt_sub_right hhigh bR
      simpa using this



private lemma WordApprox.eventually_value_ge_left' (d : WordApprox)
    {sI tI t'I : I} (ht't : t'I < tI)
    {c δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ u : I, sI ≤ u → u ≤ tI → c + δ ≤ d.f u) :
    ∀ᶠ j in atTop, ∀ i : ℕ, i < d.N j →
      (i : ℝ) / (d.N j : ℝ) ≤ (t'I : ℝ) →
      (d.sig j sI : ℝ) ≤ (i : ℝ) / (d.N j : ℝ) →
      c + δ / 2 ≤ (wordWalk (d.k j) i : ℝ) / d.r j := by
  let ε : ℝ := ((tI : ℝ) - (t'I : ℝ)) / 2
  have hε : 0 < ε := by
    have h2 : 0 < (tI : ℝ) - (t'I : ℝ) := sub_pos.mpr ((Subtype.coe_lt_coe).mpr ht't)
    exact half_pos h2
  have hNpos := d.eventually_pos_N
  have hrpos := d.eventually_pos_r
  have hdisp_small : ∀ᶠ j in atTop,
      (⨆ t : I, |((d.sig j t : ℝ) - (t : ℝ))|) < ε :=
    d.hdisp.eventually (Iio_mem_nhds hε)
  have herr_small : ∀ᶠ j in atTop,
      (⨆ t : I, dist (wordPath (d.N j) (d.r j) (d.k j) (d.sig j t)) (d.f t)) < δ / 4 :=
    d.herr.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hNpos, hrpos, hdisp_small, herr_small] with j hNj hrj hdispj herrj
  intro i hiN hhi hge
  have hgridv : (gridPoint (d.N j) i : ℝ) = (i : ℝ) / (d.N j : ℝ) :=
    gridPoint_val hNj hiN.le
  let g : I := gridPoint (d.N j) i
  have hg_hi : g ≤ t'I := by
    change (g : ℝ) ≤ (t'I : ℝ)
    rw [hgridv]
    exact hhi
  let τ : I := (d.sig j).symm g
  have hσle : d.sig j sI ≤ g := by
    change ((d.sig j sI : I) : ℝ) ≤ (g : ℝ)
    rw [hgridv]
    exact hge
  have hτ_lo : sI ≤ τ := by
    have h' : d.sig j sI ≤ d.sig j τ := by simpa [τ] using hσle
    exact (d.sig j).le_iff_le.mp h'
  have hτ_abs : |(τ : ℝ) - (g : ℝ)| ≤
      ⨆ t : I, |((d.sig j t : ℝ) - (t : ℝ))| := abs_symm_apply_sub_le (d.sig j) g
  have hτ_dist : |(τ : ℝ) - (g : ℝ)| < ε := lt_of_le_of_lt hτ_abs hdispj
  have hτ_hi : τ ≤ tI := by
    change (τ : ℝ) ≤ (tI : ℝ)
    have hgle : (g : ℝ) ≤ (t'I : ℝ) := (Subtype.coe_le_coe).mpr hg_hi
    have hτg : (τ : ℝ) - (g : ℝ) < ε := (abs_lt.mp hτ_dist).2
    have : (t'I : ℝ) < (tI : ℝ) := (Subtype.coe_lt_coe).mpr ht't
    dsimp [ε] at hτg
    linarith
  have hgapτ : c + δ ≤ d.f τ := hgap τ hτ_lo hτ_hi
  have hdist_sup : dist (wordPath (d.N j) (d.r j) (d.k j) (d.sig j τ)) (d.f τ) < δ / 4 := by
    have hle := le_ciSup (bddAbove_range_dist_comp
      (wordPath (d.N j) (d.r j) (d.k j)) d.f (d.sig j)) τ
    exact lt_of_le_of_lt hle herrj
  have hwp : wordPath (d.N j) (d.r j) (d.k j) (d.sig j τ) =
      (wordWalk (d.k j) i : ℝ) / d.r j := by
    simp only [τ, OrderIso.apply_symm_apply]
    exact wordPath_gridPoint hNj hiN
  rw [hwp] at hdist_sup
  have hreal : |(wordWalk (d.k j) i : ℝ) / d.r j - d.f τ| < δ / 4 := by
    simpa [Real.dist_eq] using hdist_sup
  have := (abs_lt.mp hreal).1
  linarith

private lemma leftLim_eq_of_continuousAt {f : D 1 ℝ} {s : I} (hs : 0 < (s : ℝ))
    (hcont : ContinuousAt f s) : Function.leftLim f s = f s := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨(0 : I), hs⟩
  exact leftLim_eq_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)

private lemma exists_lt_right_of_not_localMin_ge {f : D 1 ℝ} {a b : I}
    (hnb : ¬ IsLocalMin f b) (hmin : ∀ t : I, a ≤ t → t ≤ b → f b ≤ f t)
    {η : ℝ} (hη : 0 < η) (hηab : η < (b : ℝ) - (a : ℝ)) :
    ∃ b' : I, b < b' ∧ (b' : ℝ) < (b : ℝ) + η ∧ f b' < f b := by
  have hnb' : ¬ ∀ᶠ t in 𝓝 b, f b ≤ f t := hnb
  have hfreq : ∃ᶠ t in 𝓝 b, f t < f b :=
    (Filter.not_eventually.mp hnb').mono (fun t ht => lt_of_not_ge ht)
  have hball : Metric.ball b η ∈ 𝓝 b := Metric.ball_mem_nhds b hη
  rcases (hfreq.and_eventually hball).exists with ⟨t, htf, htball⟩
  have hdist : |(t : ℝ) - (b : ℝ)| < η := by
    simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using htball
  have hbt : b < t := by
    by_contra hnot
    have htb : t ≤ b := le_of_not_gt hnot
    have hta : (a : ℝ) ≤ (t : ℝ) := by
      have := (abs_lt.mp hdist).1
      linarith
    have hle := hmin t ((Subtype.coe_le_coe).mp hta) htb
    exact not_lt_of_ge hle htf
  have hright : (t : ℝ) < (b : ℝ) + η := by
    have := (abs_lt.mp hdist).2
    linarith
  exact ⟨t, hbt, hright, htf⟩

private lemma case_samePoint_jump (d : WordApprox) (hf : RegularExcursion d.f)
    {a b : I} (ha0 : 0 < (a : ℝ)) (hab : a < b) (hb1 : (b : ℝ) < 1)
    (hstore : Function.leftLim d.f a < d.f a ∧ d.f b = Function.leftLim d.f a ∧
      ∀ t : I, a ≤ t → t < b → Function.leftLim d.f a < d.f t) :
    ∀ θ > 0, ∀ᶠ j in atTop, ∃ p q, GoodInterval d a b θ j p q := by
  intro θ hθ
  let aR : ℝ := (a : ℝ)
  let bR : ℝ := (b : ℝ)
  have haRdef : (a : ℝ) = aR := rfl
  have hbRdef : (b : ℝ) = bR := rfl
  have habR : aR < bR := hab
  have hbR1 : bR < 1 := hb1
  have ha1 : (a : ℝ) < 1 := lt_trans hab hb1
  have hlimb : Function.leftLim d.f b = d.f b :=
    leftLim_eq_of_samePoint_jump hf hab hstore
  have hcontb : ContinuousAt d.f b := continuousAt_of_leftLim_eq hlimb
  have hnb : ¬ IsLocalMin d.f b := fun h =>
    hf.leftLim_ne_localMin a b hstore.1 hab hb1 h hstore.2.1
  let θ0 : ℝ := min (θ / 8) (min ((bR - aR) / 16) ((1 - bR) / 4))
  have hθ0pos : 0 < θ0 := by
    have h1 : 0 < θ / 8 := by linarith
    have h2 : 0 < (bR - aR) / 16 := by linarith
    have h3 : 0 < (1 - bR) / 4 := by linarith
    dsimp [θ0]; positivity
  have hθ0θ : θ0 ≤ θ / 8 := min_le_left _ _
  have hθ0ba : θ0 ≤ (bR - aR) / 16 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hθ0one : θ0 ≤ (1 - bR) / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hmin_b : ∀ t : I, a ≤ t → t ≤ b → d.f b ≤ d.f t := by
    intro t ha hb
    rcases lt_or_eq_of_le hb with hlt | rfl
    · have := hstore.2.2 t ha hlt
      rw [hstore.2.1]
      exact this.le
    · exact le_rfl
  obtain ⟨b', hbb', hb'1, hb'val⟩ :=
    exists_lt_right_of_not_localMin_ge hnb hmin_b hθ0pos (by linarith)
  have hb'_lt1 : (b' : ℝ) < 1 := by linarith [hθ0one]
  have hb'_0 : 0 < (b' : ℝ) := lt_trans ha0 (lt_trans hab hbb')
  let κ : ℝ := (d.f b - d.f b') / 2
  have hκpos : 0 < κ := by dsimp [κ]; linarith
  -- The step matching the jump at `a`.
  obtain ⟨p, hpN, hp1N, hp_lt, hp_ge, hpRat⟩ := d.exists_ceilSplit ha0 ha1
  have hNpos := d.eventually_pos_N
  have hrpos := d.eventually_pos_r
  have hp_ltg : ∀ᶠ j in atTop, (gridPoint (d.N j) (p j) : ℝ) < (d.sig j a : ℝ) := by
    filter_upwards [hp_lt, hNpos, hpN] with j hlt hj hNj
    rwa [gridPoint_val hj hNj.le]
  have hp_geg : ∀ᶠ j in atTop, (d.sig j a : ℝ) ≤ (gridPoint (d.N j) (p j + 1) : ℝ) := by
    filter_upwards [hp_ge, hNpos, hp1N] with j hge hj hNj
    rwa [gridPoint_val hj hNj.le]
  have hwp_left : Tendsto (fun j => (wordWalk (d.k j) (p j) : ℝ) / d.r j) atTop
      (𝓝 (Function.leftLim d.f a)) :=
    d.tendsto_wordWalk_div_left ha0 hpN hpRat hp_ltg
  have hrat1 : Tendsto (fun j => ((p j + 1 : ℕ) : ℝ) / (d.N j : ℝ)) atTop
      (𝓝 (a : ℝ)) := by
    have h1 : Tendsto (fun j => (p j : ℝ) / (d.N j : ℝ) + (1 : ℝ) / (d.N j : ℝ))
        atTop (𝓝 (a : ℝ)) := by
      simpa using hpRat.add (tendsto_one_div_of_tendsto_atTop d.hN)
    apply h1.congr'
    filter_upwards [hNpos] with j hj
    have hNreal : (d.N j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
    rw [Nat.cast_add, Nat.cast_one, add_div]
  have hwp_right : Tendsto (fun j => (wordWalk (d.k j) (p j + 1) : ℝ) / d.r j) atTop
      (𝓝 (d.f a)) :=
    d.tendsto_wordWalk_div_right ha1 hp1N hrat1 hp_geg
  let midV : ℝ := (Function.leftLim d.f a + d.f a) / 2
  have hmidV_gt : Function.leftLim d.f a < midV := by dsimp [midV]; linarith [hstore.1]
  have hmidV_lt : midV < d.f a := by dsimp [midV]; linarith [hstore.1]
  have hnext_event : ∀ᶠ j in atTop, wordWalk (d.k j) (p j) < wordWalk (d.k j) (p j + 1) := by
    filter_upwards [hrpos, hwp_left.eventually (Iio_mem_nhds hmidV_gt),
      hwp_right.eventually (Ioi_mem_nhds hmidV_lt)] with j hrj hl hr
    have hdiv : (wordWalk (d.k j) (p j) : ℝ) / d.r j <
        (wordWalk (d.k j) (p j + 1) : ℝ) / d.r j := lt_trans hl hr
    exact_mod_cast (div_lt_div_iff_of_pos_right hrj).mp hdiv
  obtain ⟨R, hRN, hRrat, hRval⟩ := d.exists_right_conv hb'_0 hb'_lt1
  let midW : ℝ := (d.f b' + d.f b) / 2
  have hmidW_gt : d.f b' < midW := by dsimp [midW]; linarith [hb'val]
  have hmidW_lt : midW < d.f b := by dsimp [midW]; linarith [hb'val]
  have hR_lt_event : ∀ᶠ j in atTop, wordWalk (d.k j) (R j) < wordWalk (d.k j) (p j) := by
    have hmidL : midW < Function.leftLim d.f a := by
      have := hmidW_lt
      rw [hstore.2.1] at this
      exact this
    have hL : ∀ᶠ j in atTop, (wordWalk (d.k j) (p j) : ℝ) / d.r j > midW :=
      hwp_left.eventually (Ioi_mem_nhds hmidL)
    filter_upwards [hrpos, hRval.eventually (Iio_mem_nhds hmidW_gt), hL] with j hrj hR hP
    have hdiv : (wordWalk (d.k j) (R j) : ℝ) / d.r j <
        (wordWalk (d.k j) (p j) : ℝ) / d.r j := lt_trans hR hP
    exact_mod_cast (div_lt_div_iff_of_pos_right hrj).mp hdiv
  have hR_gt_event : ∀ᶠ j in atTop, p j < R j := by
    have hbb'_R : (a : ℝ) < (b' : ℝ) := (Subtype.coe_lt_coe).mpr (lt_trans hab hbb')
    exact eventually_lt_of_tendsto_lt hNpos hpRat hRrat hbb'_R
  let Lseq : ℕ → ℕ := fun j => clampedFloorIdx (d.N j) (bR - 2 * θ0)
  have hb2θ0_0 : 0 ≤ bR - 2 * θ0 := by have := hθ0ba; linarith
  have hb2θ0_1 : bR - 2 * θ0 ≤ 1 := by linarith
  have hratL : Tendsto (fun j => (Lseq j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (bR - 2 * θ0)) :=
    clampedFloorIdx_ratio d.hN hb2θ0_0 hb2θ0_1
  have hL_low : ∀ᶠ j in atTop, bR - 3 * θ0 < (Lseq j : ℝ) / (d.N j : ℝ) :=
    hratL.eventually (Ioi_mem_nhds (by linarith))
  have hgapA_ex : ∃ δ > 0, ∀ u : I, aR ≤ (u : ℝ) → (u : ℝ) ≤ bR - θ0 →
      Function.leftLim d.f a + δ ≤ d.f u := by
    refine exists_uniform_gap_of_leftLim_Ioc (f := d.f) ha0.le (by
      have := hθ0ba; linarith) (by
      have := hθ0ba; linarith) ?_ ?_
    · intro u hu0 hu1
      rcases eq_or_lt_of_le ((Subtype.coe_le_coe).mp hu0) with heq | hlt
      · have hu_eq : u = a := Subtype.ext heq.symm
        rw [hu_eq]
        exact hstore.1
      · have hubR : (u : ℝ) < (b : ℝ) := by
          have := hθ0ba
          rw [hbRdef]
          linarith
        exact hstore.2.2 u (le_of_lt hlt) ((Subtype.coe_lt_coe).mp hubR)
    · intro u hu0 hu1
      by_contra hnot
      have hle : Function.leftLim d.f u ≤ Function.leftLim d.f a := le_of_not_gt hnot
      have hu_lt_b : u < b := by
        have hubR : (u : ℝ) < (b : ℝ) := by
          have := hθ0ba
          rw [hbRdef]
          linarith
        exact (Subtype.coe_lt_coe).mp hubR
      have hltfu : Function.leftLim d.f u < d.f u :=
        lt_of_le_of_lt hle (hstore.2.2 u (le_of_lt ((Subtype.coe_lt_coe).mp hu0)) hu_lt_b)
      obtain ⟨q, haq, hqu, hfq⟩ := hf.exists_lt_before u hltfu a ((Subtype.coe_lt_coe).mp hu0)
      have hqb : q < b := lt_trans hqu hu_lt_b
      have := hstore.2.2 q haq.le hqb
      linarith
  obtain ⟨δg, hδgpos, hgapA⟩ := hgapA_ex
  let tAR : ℝ := bR - θ0
  let tBR : ℝ := bR - 2 * θ0
  have htA_0 : 0 ≤ tAR := by have := hθ0ba; dsimp [tAR]; linarith
  have htA_1 : tAR ≤ 1 := by have := hθ0ba; dsimp [tAR]; linarith
  have htB_0 : 0 ≤ tBR := by have := hθ0ba; dsimp [tBR]; linarith
  have htB_1 : tBR ≤ 1 := by dsimp [tBR]; linarith
  let tA : I := ⟨tAR, htA_0, htA_1⟩
  let tB : I := ⟨tBR, htB_0, htB_1⟩
  have htB_tA : tB < tA := (Subtype.coe_lt_coe).mp (by dsimp [tB, tA, tBR, tAR]; linarith)
  have hvalA_ev := d.eventually_value_ge_left' (sI := a) (tI := tA) (t'I := tB)
    htB_tA hδgpos hgapA
  have hvp_upper : ∀ᶠ j in atTop,
      (wordWalk (d.k j) (p j) : ℝ) / d.r j < Function.leftLim d.f a + δg / 4 :=
    hwp_left.eventually (Iio_mem_nhds (by linarith))
  have hR_upper : ∀ᶠ j in atTop, (R j : ℝ) / (d.N j : ℝ) < bR + θ := by
    apply hRrat.eventually (Iio_mem_nhds _)
    have hb'up : (b' : ℝ) < bR + θ := by
      rw [← hbRdef]
      linarith [hb'1, hθ0θ]
    exact hb'up
  have hp_close : ∀ᶠ j in atTop, |(p j : ℝ) / (d.N j : ℝ) - (a : ℝ)| < θ := by
    have h1 : ∀ᶠ j in atTop, (a : ℝ) - θ < (p j : ℝ) / (d.N j : ℝ) :=
      hpRat.eventually (Ioi_mem_nhds (by linarith))
    have h2 : ∀ᶠ j in atTop, (p j : ℝ) / (d.N j : ℝ) < (a : ℝ) + θ :=
      hpRat.eventually (Iio_mem_nhds (by linarith))
    filter_upwards [h1, h2] with j h1' h2'
    rw [abs_lt]
    constructor <;> linarith
  filter_upwards [hNpos, hrpos, hpN, hp1N, hp_geg, hnext_event, hR_gt_event, hR_lt_event,
    hL_low, hvalA_ev, hvp_upper, hR_upper, hp_close, hRN] with j
    hNj hrj hpNj hp1Nj hpgeg hnextE hRgtE hRltE hLlow hvalAj hvpup hRup hpcl hRNj
  have hNreal : 0 < (d.N j : ℝ) := Nat.cast_pos.mpr hNj
  let L := Lseq j
  let v : ℤ := wordWalk (d.k j) (p j)
  obtain ⟨Q, hQp, hQv, hQmin⟩ :=
    exists_first_hit_eq (wordWalk_step_ge (d.k j)) hnextE
      ⟨R j, hRgtE, hRltE.le⟩
  have hQR : Q ≤ R j := by
    by_contra hnot
    have hRQ : R j < Q := lt_of_not_ge hnot
    have := hQmin (R j) hRgtE hRQ
    linarith
  have hQN : Q < d.N j := lt_of_le_of_lt hQR hRNj
  have hLQ : L < Q := by
    by_contra hnot
    have hQleL : Q ≤ L := le_of_not_gt hnot
    have hQle_top : (Q : ℝ) / (d.N j : ℝ) ≤ (tB : ℝ) := by
      have h1 : (Q : ℝ) / (d.N j : ℝ) ≤ (L : ℝ) / (d.N j : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hQleL) hNreal.le
      have h2 : (L : ℝ) / (d.N j : ℝ) ≤ tBR := clampedFloorIdx_div_le hNj hb2θ0_0
      dsimp [tB, tBR]
      linarith
    have hp_ge_div : ((p j + 1 : ℕ) : ℝ) / (d.N j : ℝ) ≤ (Q : ℝ) / (d.N j : ℝ) := by
      have hle : p j + 1 ≤ Q := by omega
      exact div_le_div_of_nonneg_right (by exact_mod_cast hle) hNreal.le
    have hside : (d.sig j a : ℝ) ≤ (Q : ℝ) / (d.N j : ℝ) := by
      have hgrid : (d.sig j a : ℝ) ≤ (gridPoint (d.N j) (p j + 1) : ℝ) := hpgeg
      have hval : (gridPoint (d.N j) (p j + 1) : ℝ) = ((p j + 1 : ℕ) : ℝ) / (d.N j : ℝ) :=
        gridPoint_val hNj hp1Nj.le
      linarith
    have hlowQ := hvalAj Q hQN hQle_top hside
    have hwQ : (wordWalk (d.k j) Q : ℝ) / d.r j =
        (wordWalk (d.k j) (p j) : ℝ) / d.r j := by rw [hQv]
    linarith [hδgpos, hlowQ, hvpup, hwQ]
  have hQ_lower : bR - 3 * θ0 < (Q : ℝ) / (d.N j : ℝ) := by
    have hLQdiv : (L : ℝ) / (d.N j : ℝ) < (Q : ℝ) / (d.N j : ℝ) :=
      (div_lt_div_iff_of_pos_right hNreal).mpr (by exact_mod_cast hLQ)
    linarith [hLlow]
  have hQ_upper : (Q : ℝ) / (d.N j : ℝ) < bR + θ := by
    have hdivle : (Q : ℝ) / (d.N j : ℝ) ≤ (R j : ℝ) / (d.N j : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hQR) hNreal.le
    linarith [hRup]
  have hclosed : ClosedInterval (wordWalk (d.k j)) (d.N j) (p j) Q := by
    refine closedInterval_of_min hQp.le hQv.symm ?_
    intro l hpl hlQ
    rcases eq_or_lt_of_le hpl with heq | hlt
    · rw [← heq]
    · rcases eq_or_lt_of_le hlQ with heqQ | hltQ
      · rw [heqQ, hQv]
      · exact (hQmin l hlt hltQ).le
  refine ⟨p j, Q, hQp.le, hQN, hclosed, hpcl, ?_⟩
  · rw [abs_lt]
    have hlow : bR - θ < (Q : ℝ) / (d.N j : ℝ) := by
      have h := hθ0θ
      linarith [hQ_lower]
    constructor
    · have := sub_lt_sub_right hlow bR
      simpa using this
    · have := sub_lt_sub_right hQ_upper bR
      simpa using this


private lemma clampedFloorIdx_eq_floor_of_lt_one {N : ℕ} (hN : 0 < N) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    clampedFloorIdx N x = ⌊(N : ℝ) * x⌋₊ := by
  dsimp [clampedFloorIdx]
  rw [ite_eq_left hN]
  have hNreal : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlt : (N : ℝ) * x < (N : ℝ) := by nlinarith
  have hle : ⌊(N : ℝ) * x⌋₊ ≤ N - 1 := by
    have hltN : ⌊(N : ℝ) * x⌋₊ < N :=
      (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg N) hx0)).mpr hlt
    omega
  exact Nat.min_eq_left hle

private lemma exists_level_near (d : WordApprox) (hf : RegularExcursion d.f)
    {j0 s : I} (hj0s : j0 < s) (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1)
    {L γ0 lo hi : ℝ}
    (_hgamma : Function.leftLim d.f j0 = γ0)
    (hcont : ContinuousAt d.f s) (hfs : d.f s = L)
    (hbtn : ∀ t : I, j0 ≤ t → t < s → L ≤ d.f t)
    (hlo0 : γ0 < lo) (hloL : lo < L) (hLhi : L < hi) (hhi : hi ≤ d.f j0)
    (hright : (∃ δ > 0, ∀ t : I, s < t → (t : ℝ) < (s : ℝ) + δ → L ≤ d.f t) ∨
              (∀ δ > 0, ∃ t : I, s < t ∧ (t : ℝ) < (s : ℝ) + δ ∧ d.f t < L))
    (m : ℕ → ℕ)
    (hm1N : ∀ᶠ j in atTop, m j + 1 < d.N j)
    (hmRat : Tendsto (fun j => (m j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (j0 : ℝ)))
    (hmGe : ∀ᶠ j in atTop, (d.sig j j0 : ℝ) ≤ ((m j + 1 : ℕ) : ℝ) / (d.N j : ℝ))
    (hmw : Tendsto (fun j => (wordWalk (d.k j) (m j) : ℝ) / d.r j) atTop (𝓝 γ0))
    (hmw1 : Tendsto (fun j => (wordWalk (d.k j) (m j + 1) : ℝ) / d.r j) atTop
      (𝓝 (d.f j0)))
    {ε : ℝ} (hε0 : 0 < ε) (hεs : ε < (s : ℝ) - (j0 : ℝ)) :
    ∃ ℓ : ℝ, lo < ℓ ∧ ℓ < hi ∧ ∀ᶠ j in atTop, ∃ τ : ℕ,
      m j < τ ∧ τ < d.N j ∧
      wordWalk (d.k j) (m j) ≤ ⌊d.r j * ℓ⌋ ∧
      ⌊d.r j * ℓ⌋ < wordWalk (d.k j) (m j + 1) ∧
      wordWalk (d.k j) τ = ⌊d.r j * ℓ⌋ ∧
      (∀ l : ℕ, m j < l → l < τ → wordWalk (d.k j) τ < wordWalk (d.k j) l) ∧
      |(τ : ℝ) / (d.N j : ℝ) - (s : ℝ)| < ε := by
  have hNpos := d.eventually_pos_N
  have hrpos := d.eventually_pos_r
  let sR : ℝ := (s : ℝ)
  let j0R : ℝ := (j0 : ℝ)
  have hj0sR : j0R < sR := (Subtype.coe_lt_coe).mpr hj0s
  have hsRj : 0 < sR - j0R := sub_pos.mpr hj0sR
  have h0sR : 0 ≤ sR := by
    have htmp := hj0sR
    dsimp [j0R] at htmp
    linarith [(j0 : I).2.1, htmp]
  have hsR0 : 0 < sR := hs0
  have hsR1 : sR < 1 := hs1
  rcases hright with ⟨δ0, hδ0, hright0⟩ | hdips
  · -- `s` is a local minimum from the right.
    have h0s : 0 < (s : ℝ) := hs0
    let η : ℝ := min (ε / 2) ((sR - j0R) / 2)
    have hη0 : 0 < η := lt_min (by linarith) (by linarith)
    have hηε : η ≤ ε / 2 := min_le_left _ _
    have hηsj : η ≤ (sR - j0R) / 2 := min_le_right _ _
    let δs : ℝ := min δ0 ((sR - j0R) / 2)
    have hδs0 : 0 < δs := lt_min hδ0 (by linarith)
    have hloc_s : IsLocalMin d.f s := by
      have hmem : Metric.ball s δs ∈ 𝓝 s := Metric.ball_mem_nhds s hδs0
      filter_upwards [hmem] with t ht
      have hdist : |(t : ℝ) - (s : ℝ)| < δs := by
        simpa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht
      by_cases hts : t < s
      · have ht0 : j0 < t := by
          have := (abs_lt.mp hdist).1
          have hδle : δs ≤ (sR - j0R) / 2 := min_le_right _ _
          have h1 : sR - δs < (t : ℝ) := by linarith
          have h2 : j0R ≤ sR - δs := by linarith
          exact (Subtype.coe_lt_coe).mp (by linarith)
        simpa [hfs] using hbtn t ht0.le hts
      · have hts' : s ≤ t := le_of_not_gt hts
        rcases eq_or_lt_of_le hts' with heq | hgt
        · rw [← heq, hfs]
        · have hltδ0 : (t : ℝ) < (s : ℝ) + δ0 := by
            have := (abs_lt.mp hdist).2
            have hδle : δs ≤ δ0 := min_le_left _ _
            linarith
          simpa [hfs] using hright0 t hgt hltδ0
    have hval_gt : ∀ u : I, j0 ≤ u → (u : ℝ) ≤ sR - η → L < d.f u := by
      intro u hu0 hu1
      by_cases hujeq : u = j0
      · rw [hujeq]
        exact lt_of_lt_of_le hLhi hhi
      · have hj0u : j0 < u := lt_of_le_of_ne hu0 (Ne.symm hujeq)
        have hus : u < s := by
          have h1 : sR - η < sR := by dsimp [sR]; linarith
          exact (Subtype.coe_lt_coe).mp (by linarith)
        have hlu : L ≤ d.f u := hbtn u hu0 hus
        by_contra hnot
        have hfu : d.f u = L := le_antisymm (le_of_not_gt hnot) hlu
        have hloc_u : IsLocalMin d.f u := by
          have hmem : Set.Ioo j0 s ∈ 𝓝 u := Ioo_mem_nhds hj0u hus
          filter_upwards [hmem] with t ht
          rw [hfu]
          exact hbtn t ht.1.le ht.2
        have h0u : 0 < (u : ℝ) := lt_of_le_of_lt (j0 : I).2.1 (by exact_mod_cast hj0u)
        exact hf.localMin_ne u s h0u hus hs1 hloc_u hloc_s (by rw [hfu, hfs])
    have hleft_gt : ∀ u : I, j0 < u → (u : ℝ) ≤ sR - η → L < Function.leftLim d.f u := by
      intro u hu0 hu1
      have hus : u < s := by
        have h1 : sR - η < sR := by dsimp [sR]; linarith
        exact (Subtype.coe_lt_coe).mp (by linarith)
      have hge : L ≤ Function.leftLim d.f u :=
        leftLim_ge_of_forall_ge hu0 (fun v hjv hvu => hbtn v hjv (lt_trans hvu hus))
      rcases eq_or_lt_of_le hge with heq | hlt
      · exfalso
        have hfu := hval_gt u hu0.le hu1
        have hltfu : Function.leftLim d.f u < d.f u := by rw [← heq]; exact hfu
        obtain ⟨q, hjq, hqu, hfq⟩ := hf.exists_lt_before u hltfu j0 hu0
        have hqL : L ≤ d.f q := hbtn q hjq.le (lt_trans hqu hus)
        linarith
      · exact hlt
    have hgap_ex : ∃ δg > 0, ∀ u : I, j0 ≤ u → (u : ℝ) ≤ sR - η → L + δg ≤ d.f u := by
      refine exists_uniform_gap_of_leftLim_Ioc (f := d.f) (j0 : I).2.1
        (by dsimp [j0R, sR]; linarith) (by dsimp [sR]; linarith) ?_ ?_
      · intro u hu0 hu1
        exact hval_gt u hu0 hu1
      · intro u hu0 hu1
        exact hleft_gt u ((Subtype.coe_lt_coe).mp hu0) hu1
    obtain ⟨δg, hδgpos, hgapG⟩ := hgap_ex
    have hLmin : L < min (L + δg / 2) hi := lt_min (by linarith) hLhi
    obtain ⟨ℓ, hℓ_gt, hℓ_lt⟩ := exists_between hLmin
    have hℓ_lo : lo < ℓ := lt_trans hloL hℓ_gt
    have hℓ_hi : ℓ < hi := lt_of_lt_of_le hℓ_lt (min_le_right _ _)
    have hℓ_gap : ℓ < L + δg / 2 := lt_of_lt_of_le hℓ_lt (min_le_left _ _)
    refine ⟨ℓ, hℓ_lo, hℓ_hi, ?_⟩
    have hsmall_ev : ∀ᶠ t in 𝓝 s, d.f t < ℓ :=
      hcont.tendsto.eventually (Iio_mem_nhds (by rw [hfs]; exact hℓ_gt))
    rcases Metric.mem_nhds_iff.mp hsmall_ev with ⟨δℓ, hδℓpos, hδℓ⟩
    let η2 : ℝ := min (min (η / 2) ((sR - j0R) / 2)) (δℓ / 2)
    have hη2pos : 0 < η2 := lt_min (lt_min (by linarith) (by linarith)) (by linarith)
    have hη2η : η2 ≤ η / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
    have hη2sj : η2 ≤ (sR - j0R) / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
    have hη2δ : η2 ≤ δℓ / 2 := min_le_right _ _
    let twR : ℝ := sR - η2 / 2
    have htw_gt : j0R < twR := by dsimp [twR]; linarith
    have htw_lt : twR < sR := by dsimp [twR]; linarith
    have htw_0 : 0 < twR := lt_of_le_of_lt (j0 : I).2.1 htw_gt
    have htw_1 : twR < 1 := by dsimp [twR]; linarith [hsR1]
    let tw : I := ⟨twR, htw_0.le, htw_1.le⟩
    have htw_gt_j0 : j0 < tw := (Subtype.coe_lt_coe).mp htw_gt
    have htw_lt_s : tw < s := (Subtype.coe_lt_coe).mp htw_lt
    have htw_f : d.f tw < ℓ := by
      apply hδℓ
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      have hpos : 0 ≤ (sR - twR) := by linarith
      rw [abs_of_nonpos (by linarith)]
      dsimp [tw, twR]
      linarith
    have htw_0I : (0 : ℝ) < (tw : ℝ) := by simpa [tw] using htw_0
    have htw_1I : (tw : ℝ) < 1 := by simpa [tw] using htw_1
    obtain ⟨S, hSN, hSrat, hSval⟩ := d.exists_right_conv htw_0I htw_1I
    let Eseq : ℕ → ℕ := fun j => ⌊(d.N j : ℝ) * (sR - ε)⌋₊
    have hse_0 : 0 ≤ sR - ε := by
      have h0j0R : 0 ≤ j0R := (j0 : I).2.1
      linarith [hεs, h0j0R]
    have hse_1 : sR - ε < 1 := by dsimp [sR]; linarith
    have hwmlt : ∀ᶠ j in atTop, (wordWalk (d.k j) (m j) : ℝ) / d.r j < ℓ :=
      hmw.eventually (Iio_mem_nhds (by linarith))
    have hwm1gt : ∀ᶠ j in atTop, ℓ < (wordWalk (d.k j) (m j + 1) : ℝ) / d.r j :=
      hmw1.eventually (Ioi_mem_nhds (by linarith))
    have hSltℓ : ∀ᶠ j in atTop, (wordWalk (d.k j) (S j) : ℝ) / d.r j < ℓ :=
      hSval.eventually (Iio_mem_nhds htw_f)
    have hmS : ∀ᶠ j in atTop, m j < S j :=
      eventually_lt_of_tendsto_lt hNpos hmRat hSrat htw_gt_j0
    have hS_upper : ∀ᶠ j in atTop, (S j : ℝ) / (d.N j : ℝ) < sR + ε :=
      hSrat.eventually (Iio_mem_nhds (by dsimp [sR]; linarith))
    let tGI : I := ⟨sR - η, by linarith, by dsimp [sR]; linarith⟩
    let tEI : I := ⟨sR - ε, hse_0, hse_1.le⟩
    have htE_tG : tEI < tGI := (Subtype.coe_lt_coe).mp (by dsimp [tEI, tGI]; linarith)
    have hvalE := d.eventually_value_ge_left' (sI := j0) (tI := tGI) (t'I := tEI)
      htE_tG hδgpos (by
        intro u hu0 hu1
        exact hgapG u hu0 hu1)
    filter_upwards [hNpos, hrpos, hm1N, hmGe, hwmlt, hwm1gt, hSN, hSltℓ, hmS, hS_upper, hvalE] with j
      hNj hrj hm1Nj hmgej hwmltj hwm1gtj hSNj hSltj hmSj hSupj hvalEj
    have hNreal : 0 < (d.N j : ℝ) := Nat.cast_pos.mpr hNj
    let v : ℤ := ⌊d.r j * ℓ⌋
    have hwm_le : wordWalk (d.k j) (m j) ≤ v := by
      have hlt : (wordWalk (d.k j) (m j) : ℝ) < d.r j * ℓ := by
        have := (div_lt_iff₀ hrj).mp hwmltj
        linarith
      exact Int.le_floor.mpr hlt.le
    have hv_lt_wm1 : v < wordWalk (d.k j) (m j + 1) := by
      have hlt : d.r j * ℓ < (wordWalk (d.k j) (m j + 1) : ℝ) := by
        have := (lt_div_iff₀ hrj).mp hwm1gtj
        linarith
      exact Int.floor_lt.mpr hlt
    have hS_le : wordWalk (d.k j) (S j) ≤ v := by
      have hlt : (wordWalk (d.k j) (S j) : ℝ) < d.r j * ℓ := by
        have := (div_lt_iff₀ hrj).mp hSltj
        linarith
      exact Int.le_floor.mpr hlt.le
    obtain ⟨τ, hmτ, hτv, hτmin⟩ :=
      exists_first_hit_eq (wordWalk_step_ge (d.k j)) hv_lt_wm1 ⟨S j, hmSj, hS_le⟩
    have hτ_le_S : τ ≤ S j := by
      by_contra hnot
      have hSτ : S j < τ := lt_of_not_ge hnot
      have := hτmin (S j) hmSj hSτ
      linarith
    have hτN : τ < d.N j := lt_of_le_of_lt hτ_le_S hSNj
    let E := Eseq j
    have hEN : E < d.N j := by
      have hlt : (d.N j : ℝ) * (sR - ε) < (d.N j : ℝ) := by nlinarith
      have := (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg (d.N j)) hse_0)).mpr hlt
      dsimp [E, Eseq]; exact this
    have hE_lt_τ : E < τ := by
      by_contra hnot
      have hτE : τ ≤ E := le_of_not_gt hnot
      have hτ_ge_side : (d.sig j j0 : ℝ) ≤ (τ : ℝ) / (d.N j : ℝ) := by
        have h1 : (d.sig j j0 : ℝ) ≤ ((m j + 1 : ℕ) : ℝ) / (d.N j : ℝ) := hmgej
        have h2 : ((m j + 1 : ℕ) : ℝ) / (d.N j : ℝ) ≤ (τ : ℝ) / (d.N j : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (show m j + 1 ≤ τ by omega)) hNreal.le
        linarith
      have hτ_le_tE : (τ : ℝ) / (d.N j : ℝ) ≤ (tEI : ℝ) := by
        have h1 : (τ : ℝ) / (d.N j : ℝ) ≤ (E : ℝ) / (d.N j : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hτE) hNreal.le
        have h2 : (E : ℝ) / (d.N j : ℝ) ≤ sR - ε := by
          have hfloor : (E : ℝ) ≤ (d.N j : ℝ) * (sR - ε) :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg (d.N j)) hse_0)
          rw [div_le_iff₀ hNreal]
          simpa [mul_comm] using hfloor
        dsimp [tEI]
        linarith
      have hlow := hvalEj τ hτN hτ_le_tE hτ_ge_side
      have hv_le : (v : ℝ) ≤ d.r j * ℓ := Int.le_floor.mp le_rfl
      have hτ_upp : (wordWalk (d.k j) τ : ℝ) / d.r j ≤ ℓ := by
        have hle : (wordWalk (d.k j) τ : ℝ) ≤ d.r j * ℓ := by rw [hτv]; exact hv_le
        exact (div_le_iff₀ hrj).mpr (by simpa [mul_comm] using hle)
      linarith [hδgpos, hlow, hℓ_gap, hτ_upp]
    have hτ_upper : (τ : ℝ) / (d.N j : ℝ) < sR + ε := by
      have hdiv : (τ : ℝ) / (d.N j : ℝ) ≤ (S j : ℝ) / (d.N j : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hτ_le_S) hNreal.le
      linarith [hSupj]
    have hτ_lower : sR - ε < (τ : ℝ) / (d.N j : ℝ) := by
      have hE1 : (d.N j : ℝ) * (sR - ε) < (E : ℝ) + 1 := by
        dsimp [E, Eseq]
        exact Nat.lt_floor_add_one ((d.N j : ℝ) * (sR - ε))
      have h1 : sR - ε < ((E : ℝ) + 1) / (d.N j : ℝ) := by
        have hthis := (div_lt_div_iff_of_pos_right hNreal).mpr hE1
        have hcancel : ((d.N j : ℝ) * (sR - ε)) / (d.N j : ℝ) = sR - ε := by
          field_simp [hNreal.ne']
        rwa [hcancel] at hthis
      have h2 : ((E : ℝ) + 1) ≤ (τ : ℝ) := by
        have : E + 1 ≤ τ := by omega
        exact_mod_cast this
      have h3 : ((E : ℝ) + 1) / (d.N j : ℝ) ≤ (τ : ℝ) / (d.N j : ℝ) :=
        div_le_div_of_nonneg_right h2 hNreal.le
      linarith
    have hτmin' : ∀ l : ℕ, m j < l → l < τ → wordWalk (d.k j) τ < wordWalk (d.k j) l := by
      intro l h1 h2
      rw [hτv]
      exact hτmin l h1 h2
    refine ⟨τ, hmτ, hτN, hwm_le, hv_lt_wm1, hτv, hτmin', ?_⟩
    rw [abs_lt]
    constructor <;> linarith
  · -- Values below `L` arbitrarily close to the right of `s`.
    let η : ℝ := min (ε / 2) ((1 - sR) / 2)
    have hη0 : 0 < η := lt_min (by linarith) (by dsimp [sR]; linarith)
    have hηε : η ≤ ε / 2 := min_le_left _ _
    have hη1 : η ≤ (1 - sR) / 2 := min_le_right _ _
    obtain ⟨td, hstd, htd_lt, htd_val⟩ := hdips η hη0
    have htdR_gt : sR < (td : ℝ) := (Subtype.coe_lt_coe).mpr hstd
    have htd_1 : (td : ℝ) < 1 := by
      have h1 : (td : ℝ) < sR + η := htd_lt
      linarith [hη1, hsR1]
    have htd_0 : 0 < (td : ℝ) := lt_trans hs0 htdR_gt
    have hmaxL : max lo (d.f td) < L := max_lt hloL htd_val
    obtain ⟨ℓ, hℓ_gt, hℓ_lt⟩ := exists_between hmaxL
    have hℓ_lo : lo < ℓ := lt_of_le_of_lt (le_max_left _ _) hℓ_gt
    have hℓ_hi : ℓ < hi := lt_trans hℓ_lt hLhi
    refine ⟨ℓ, hℓ_lo, hℓ_hi, ?_⟩
    have htd_ℓ : d.f td < ℓ := lt_of_le_of_lt (le_max_right _ _) hℓ_gt
    have hgapG_ex : ∃ δg > 0, ∀ u : I, j0 ≤ u → u ≤ s → ℓ + δg ≤ d.f u := by
      refine exists_uniform_gap_of_leftLim_Ioc (f := d.f) (j0 : I).2.1
        (by exact (Subtype.coe_le_coe).mpr hj0s.le) (by linarith : (s : ℝ) ≤ 1) ?_ ?_
      · intro u hu0 hu1
        rcases eq_or_lt_of_le hu1 with heq | hlt
        · have huI : u = s := Subtype.ext heq
          rw [huI, hfs]
          exact hℓ_lt
        · exact lt_of_lt_of_le hℓ_lt (hbtn u hu0 hlt)
      · intro u hu0 hu1
        rcases eq_or_lt_of_le hu1 with heq | hlt
        · have huI : u = s := Subtype.ext heq
          rw [huI, leftLim_eq_of_continuousAt hs0 hcont, hfs]
          exact hℓ_lt
        · have hltI : u < s := (Subtype.coe_lt_coe).mp hlt
          have hj0u : j0 < u := (Subtype.coe_lt_coe).mp hu0
          have hfu : ℓ < d.f u := lt_of_lt_of_le hℓ_lt (hbtn u hu0.le hlt)
          have hge : ℓ ≤ Function.leftLim d.f u := by
            by_contra hnot
            have hle : Function.leftLim d.f u < ℓ := lt_of_not_ge hnot
            have hltfu : Function.leftLim d.f u < d.f u := lt_trans hle hfu
            obtain ⟨q, hjq, hqu, hfq⟩ := hf.exists_lt_before u hltfu j0 hj0u
            have hqL : L ≤ d.f q := hbtn q hjq.le (lt_trans hqu hltI)
            linarith
          rcases eq_or_lt_of_le hge with heqL | hltL
          · exfalso
            have hltfu : Function.leftLim d.f u < d.f u := by rw [← heqL]; exact hfu
            obtain ⟨q, hjq, hqu, hfq⟩ := hf.exists_lt_before u hltfu j0 hj0u
            have hqL : L ≤ d.f q := hbtn q hjq.le (lt_trans hqu hltI)
            linarith
          · exact hltL
    obtain ⟨δg, hδgpos, hgapG⟩ := hgapG_ex
    obtain ⟨S, hSN, hSrat, hSval⟩ := d.exists_right_conv htd_0 htd_1
    let Eseq : ℕ → ℕ := fun j => ⌊(d.N j : ℝ) * (sR - ε / 2)⌋₊
    have hse_0 : 0 ≤ sR - ε / 2 := by
      have h0j0R : 0 ≤ j0R := (j0 : I).2.1
      linarith [hεs, h0j0R]
    have hse_1 : sR - ε / 2 < 1 := by dsimp [sR]; linarith
    have hwmlt : ∀ᶠ j in atTop, (wordWalk (d.k j) (m j) : ℝ) / d.r j < ℓ :=
      hmw.eventually (Iio_mem_nhds (by linarith))
    have hwm1gt : ∀ᶠ j in atTop, ℓ < (wordWalk (d.k j) (m j + 1) : ℝ) / d.r j :=
      hmw1.eventually (Ioi_mem_nhds (by linarith))
    have hSltℓ : ∀ᶠ j in atTop, (wordWalk (d.k j) (S j) : ℝ) / d.r j < ℓ :=
      hSval.eventually (Iio_mem_nhds htd_ℓ)
    have hmS : ∀ᶠ j in atTop, m j < S j := by
      have hsd : (s : ℝ) < (td : ℝ) := (Subtype.coe_lt_coe).mpr hstd
      have hst : j0R < (td : ℝ) := lt_trans hj0sR hsd
      exact eventually_lt_of_tendsto_lt hNpos hmRat hSrat hst
    have hS_upper : ∀ᶠ j in atTop, (S j : ℝ) / (d.N j : ℝ) < sR + ε := by
      apply hSrat.eventually (Iio_mem_nhds _)
      linarith [htd_lt, hηε, hε0]
    let tEI : I := ⟨sR - ε / 2, hse_0, hse_1.le⟩
    have hvalE := d.eventually_value_ge_left' (sI := j0) (tI := s) (t'I := tEI)
      (Subtype.coe_lt_coe.mp (by dsimp [tEI, sR]; linarith)) hδgpos hgapG
    filter_upwards [hNpos, hrpos, hm1N, hmGe, hwmlt, hwm1gt, hSN, hSltℓ, hmS, hS_upper, hvalE] with j
      hNj hrj hm1Nj hmgej hwmltj hwm1gtj hSNj hSltj hmSj hSupj hvalEj
    have hNreal : 0 < (d.N j : ℝ) := Nat.cast_pos.mpr hNj
    let v : ℤ := ⌊d.r j * ℓ⌋
    have hwm_le : wordWalk (d.k j) (m j) ≤ v := by
      have hlt : (wordWalk (d.k j) (m j) : ℝ) < d.r j * ℓ := by
        have := (div_lt_iff₀ hrj).mp hwmltj; linarith
      exact Int.le_floor.mpr hlt.le
    have hv_lt_wm1 : v < wordWalk (d.k j) (m j + 1) := by
      have hlt : d.r j * ℓ < (wordWalk (d.k j) (m j + 1) : ℝ) := by
        have := (lt_div_iff₀ hrj).mp hwm1gtj; linarith
      exact Int.floor_lt.mpr hlt
    have hS_le : wordWalk (d.k j) (S j) ≤ v := by
      have hlt : (wordWalk (d.k j) (S j) : ℝ) < d.r j * ℓ := by
        have := (div_lt_iff₀ hrj).mp hSltj; linarith
      exact Int.le_floor.mpr hlt.le
    obtain ⟨τ, hmτ, hτv, hτmin⟩ :=
      exists_first_hit_eq (wordWalk_step_ge (d.k j)) hv_lt_wm1 ⟨S j, hmSj, hS_le⟩
    have hτ_le_S : τ ≤ S j := by
      by_contra hnot
      have hSτ : S j < τ := lt_of_not_ge hnot
      have := hτmin (S j) hmSj hSτ
      linarith
    have hτN : τ < d.N j := lt_of_le_of_lt hτ_le_S hSNj
    let E := Eseq j
    have hE_lt_τ : E < τ := by
      by_contra hnot
      have hτE : τ ≤ E := le_of_not_gt hnot
      have hτ_ge_side : (d.sig j j0 : ℝ) ≤ (τ : ℝ) / (d.N j : ℝ) := by
        have h1 : (d.sig j j0 : ℝ) ≤ ((m j + 1 : ℕ) : ℝ) / (d.N j : ℝ) := hmgej
        have h2 : ((m j + 1 : ℕ) : ℝ) / (d.N j : ℝ) ≤ (τ : ℝ) / (d.N j : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast (show m j + 1 ≤ τ by omega)) hNreal.le
        linarith
      have hτ_le_tE : (τ : ℝ) / (d.N j : ℝ) ≤ (tEI : ℝ) := by
        have h1 : (τ : ℝ) / (d.N j : ℝ) ≤ (E : ℝ) / (d.N j : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hτE) hNreal.le
        have h2 : (E : ℝ) / (d.N j : ℝ) ≤ sR - ε / 2 := by
          have hfloor : (E : ℝ) ≤ (d.N j : ℝ) * (sR - ε / 2) :=
            Nat.floor_le (mul_nonneg (Nat.cast_nonneg (d.N j)) hse_0)
          rw [div_le_iff₀ hNreal]
          simpa [mul_comm] using hfloor
        dsimp [tEI]
        linarith
      have hlow := hvalEj τ hτN hτ_le_tE hτ_ge_side
      have hv_le : (v : ℝ) ≤ d.r j * ℓ := Int.le_floor.mp le_rfl
      have hτ_upp : (wordWalk (d.k j) τ : ℝ) / d.r j ≤ ℓ := by
        have hle : (wordWalk (d.k j) τ : ℝ) ≤ d.r j * ℓ := by rw [hτv]; exact hv_le
        exact (div_le_iff₀ hrj).mpr (by simpa [mul_comm] using hle)
      linarith [hδgpos, hlow, hτ_upp]
    have hτ_upper : (τ : ℝ) / (d.N j : ℝ) < sR + ε := by
      have hdiv : (τ : ℝ) / (d.N j : ℝ) ≤ (S j : ℝ) / (d.N j : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hτ_le_S) hNreal.le
      linarith [hSupj]
    have hτ_lower : sR - ε < (τ : ℝ) / (d.N j : ℝ) := by
      have hE1 : (d.N j : ℝ) * (sR - ε / 2) < (E : ℝ) + 1 := by
        dsimp [E, Eseq]
        exact Nat.lt_floor_add_one ((d.N j : ℝ) * (sR - ε / 2))
      have h1 : sR - ε / 2 < ((E : ℝ) + 1) / (d.N j : ℝ) := by
        have hthis := (div_lt_div_iff_of_pos_right hNreal).mpr hE1
        have hcancel : ((d.N j : ℝ) * (sR - ε / 2)) / (d.N j : ℝ) = sR - ε / 2 := by
          field_simp [hNreal.ne']
        rwa [hcancel] at hthis
      have h2 : ((E : ℝ) + 1) ≤ (τ : ℝ) := by
        have : E + 1 ≤ τ := by omega
        exact_mod_cast this
      have h3 : ((E : ℝ) + 1) / (d.N j : ℝ) ≤ (τ : ℝ) / (d.N j : ℝ) :=
        div_le_div_of_nonneg_right h2 hNreal.le
      linarith
    have hτmin' : ∀ l : ℕ, m j < l → l < τ → wordWalk (d.k j) τ < wordWalk (d.k j) l := by
      intro l h1 h2
      rw [hτv]
      exact hτmin l h1 h2
    refine ⟨τ, hmτ, hτN, hwm_le, hv_lt_wm1, hτv, hτmin', ?_⟩
    rw [abs_lt]
    constructor <;> linarith

private lemma exists_seq_of_eventually_exists {P : ℕ → ℕ → Prop}
    (h : ∀ᶠ j in atTop, ∃ n, P j n) :
    ∃ f : ℕ → ℕ, ∀ᶠ j in atTop, P j (f j) := by
  classical
  let f : ℕ → ℕ := fun j =>
    @dite ℕ (∃ n, P j n) (Classical.propDecidable (∃ n, P j n))
      (fun hj => Classical.choose hj) (fun _ => 0)
  refine ⟨f, ?_⟩
  filter_upwards [h] with j hj
  simp only [f, dite_eq_left hj]
  exact Classical.choose_spec hj

private lemma case_sameLoop (d : WordApprox) (hf : RegularExcursion d.f)
    {j0 a b : I} (hj0a : j0 < a) (hab : a < b) (hb1 : (b : ℝ) < 1)
    (h1 : Function.leftLim d.f a < d.f j0)
    (h2 : Function.leftLim d.f b < Function.leftLim d.f a)
    (h3 : Function.leftLim d.f j0 < Function.leftLim d.f b)
    (h4 : ∀ t : I, j0 ≤ t → t < a → Function.leftLim d.f a ≤ d.f t)
    (h5 : ∀ t : I, j0 ≤ t → t < b → Function.leftLim d.f b ≤ d.f t) :
    ∀ θ > 0, ∀ᶠ j in atTop, ∃ p q, GoodInterval d a b θ j p q := by
  intro θ hθ
  have h0j0 : 0 ≤ (j0 : ℝ) := (j0 : I).2.1
  have hj0pos : 0 < (j0 : ℝ) := by
    by_contra hnot
    have hj00 : (j0 : ℝ) = 0 := le_antisymm (le_of_not_gt hnot) h0j0
    have hleft0 : Function.leftLim d.f j0 = 0 := by
      have : j0 = 0 := Subtype.ext hj00
      rw [this]
      exact leftLim_zero_eq_zero hf
    have := h3
    have hf0 : d.f j0 = 0 := by
      have : j0 = 0 := Subtype.ext hj00
      rw [this, hf.zero]
    linarith
  have ha0 : 0 < (a : ℝ) := lt_of_le_of_lt h0j0 (by exact_mod_cast hj0a)
  have hj0aR : (j0 : ℝ) < (a : ℝ) := (Subtype.coe_lt_coe).mpr hj0a
  have habR : (a : ℝ) < (b : ℝ) := (Subtype.coe_lt_coe).mpr hab
  have ha1 : (a : ℝ) < 1 := by linarith
  have hj0_1 : (j0 : ℝ) < 1 := by linarith
  have hleft_eq := leftLim_eq_of_sameLoop hf hj0a (lt_trans hj0a hab) h4 h5
  have hlea : Function.leftLim d.f a = d.f a := hleft_eq.1
  have hleb : Function.leftLim d.f b = d.f b := hleft_eq.2
  have hcont_a : ContinuousAt d.f a := continuousAt_of_leftLim_eq hlea
  have hcont_b : ContinuousAt d.f b := continuousAt_of_leftLim_eq hleb
  let α : ℝ := Function.leftLim d.f a
  let β : ℝ := Function.leftLim d.f b
  let γ0 : ℝ := Function.leftLim d.f j0
  have hj0b : j0 < b := lt_trans hj0a hab
  let θ0 : ℝ := min (θ / 8) (min (((a : ℝ) - (j0 : ℝ)) / 8) (min (((b : ℝ) - (a : ℝ)) / 8) (((1 - (b : ℝ)) / 8))))
  have hθ0pos : 0 < θ0 := by
    have h1' : 0 < θ / 8 := by linarith
    have h2' : 0 < (a : ℝ) - (j0 : ℝ) := by
      have := (Subtype.coe_lt_coe).mpr hj0a
      linarith
    have h3' : 0 < (b : ℝ) - (a : ℝ) := by
      have := (Subtype.coe_lt_coe).mpr hab
      linarith
    have h4' : 0 < 1 - (b : ℝ) := by linarith
    dsimp [θ0]
    positivity
  have hθ0θ : θ0 ≤ θ / 8 := min_le_left _ _
  have hθ0j0 : θ0 ≤ ((a : ℝ) - (j0 : ℝ)) / 8 :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hθ0r : θ0 ≤ min (((b : ℝ) - (a : ℝ)) / 8) (((1 - (b : ℝ)) / 8)) :=
    le_trans (min_le_right _ _) (min_le_right _ _)
  have hθ0ba : θ0 ≤ ((b : ℝ) - (a : ℝ)) / 8 := le_trans hθ0r (min_le_left _ _)
  have hθ0b1 : θ0 ≤ (1 - (b : ℝ)) / 8 := le_trans hθ0r (min_le_right _ _)
  obtain ⟨m, hmN, hm1N, hm_lt, hm_ge, hmRat⟩ := d.exists_ceilSplit hj0pos hj0_1
  have hNpos := d.eventually_pos_N
  have hrpos := d.eventually_pos_r
  have hm_ltg : ∀ᶠ j in atTop, (gridPoint (d.N j) (m j) : ℝ) < (d.sig j j0 : ℝ) := by
    filter_upwards [hm_lt, hNpos, hmN] with j hlt hj hNj
    rwa [gridPoint_val hj hNj.le]
  have hm_geg : ∀ᶠ j in atTop,
      (d.sig j j0 : ℝ) ≤ (gridPoint (d.N j) (m j + 1) : ℝ) := by
    filter_upwards [hm_ge, hNpos, hm1N] with j hge hj hlt
    rwa [gridPoint_val hj hlt.le]
  have hmw : Tendsto (fun j => (wordWalk (d.k j) (m j) : ℝ) / d.r j) atTop
      (𝓝 (Function.leftLim d.f j0)) :=
    d.tendsto_wordWalk_div_left hj0pos hmN hmRat hm_ltg
  have hmRat1 : Tendsto (fun j => ((m j + 1 : ℕ) : ℝ) / (d.N j : ℝ)) atTop
      (𝓝 (j0 : ℝ)) := by
    have h1' : Tendsto (fun j => (m j : ℝ) / (d.N j : ℝ) + (1 : ℝ) / (d.N j : ℝ))
        atTop (𝓝 (j0 : ℝ)) := by
      simpa using hmRat.add (tendsto_one_div_of_tendsto_atTop d.hN)
    apply h1'.congr'
    filter_upwards [hNpos] with j hj
    have hNreal : (d.N j : ℝ) ≠ 0 := (Nat.cast_pos.mpr hj).ne'
    rw [Nat.cast_add, Nat.cast_one, add_div]
  have hmw1 : Tendsto (fun j => (wordWalk (d.k j) (m j + 1) : ℝ) / d.r j) atTop
      (𝓝 (d.f j0)) :=
    d.tendsto_wordWalk_div_right hj0_1 hm1N hmRat1 hm_geg
  have hright_a : (∃ δ > 0, ∀ t : I, a < t → (t : ℝ) < (a : ℝ) + δ →
        Function.leftLim d.f a ≤ d.f t) ∨
      (∀ δ > 0, ∃ t : I, a < t ∧ (t : ℝ) < (a : ℝ) + δ ∧ d.f t < Function.leftLim d.f a) := by
    by_cases hloc : ∃ δ > 0, ∀ t : I, a < t → (t : ℝ) < (a : ℝ) + δ →
        Function.leftLim d.f a ≤ d.f t
    · exact Or.inl hloc
    · right
      intro δ hδ
      by_contra hno
      push Not at hno
      exact hloc ⟨δ, hδ, fun t ht hlt => hno t ht hlt⟩
  have hright_b : (∃ δ > 0, ∀ t : I, b < t → (t : ℝ) < (b : ℝ) + δ →
        Function.leftLim d.f b ≤ d.f t) ∨
      (∀ δ > 0, ∃ t : I, b < t ∧ (t : ℝ) < (b : ℝ) + δ ∧ d.f t < Function.leftLim d.f b) := by
    by_cases hloc : ∃ δ > 0, ∀ t : I, b < t → (t : ℝ) < (b : ℝ) + δ →
        Function.leftLim d.f b ≤ d.f t
    · exact Or.inl hloc
    · right
      intro δ hδ
      by_contra hno
      push Not at hno
      exact hloc ⟨δ, hδ, fun t ht hlt => hno t ht hlt⟩
  have hright_a' : (∃ δ > 0, ∀ t : I, a < t → (t : ℝ) < (a : ℝ) + δ → d.f a ≤ d.f t) ∨
      (∀ δ > 0, ∃ t : I, a < t ∧ (t : ℝ) < (a : ℝ) + δ ∧ d.f t < d.f a) := by
    simpa [hlea] using hright_a
  have hright_b' : (∃ δ > 0, ∀ t : I, b < t → (t : ℝ) < (b : ℝ) + δ → d.f b ≤ d.f t) ∨
      (∀ δ > 0, ∃ t : I, b < t ∧ (t : ℝ) < (b : ℝ) + δ ∧ d.f t < d.f b) := by
    simpa [hleb] using hright_b
  have hεa : θ0 < (a : ℝ) - (j0 : ℝ) := by
    have haR_j : (j0 : ℝ) < (a : ℝ) := (Subtype.coe_lt_coe).mpr hj0a
    linarith
  have hεb : θ0 < (b : ℝ) - (j0 : ℝ) := by
    have hbR_j : (j0 : ℝ) < (b : ℝ) := (Subtype.coe_lt_coe).mpr hj0b
    have := hεa
    linarith
  have hloa0 : γ0 < (α + β) / 2 := by
    dsimp [α, β, γ0]; linarith [h2, h3]
  have hloaL : (α + β) / 2 < d.f a := by
    dsimp [α, β]; have : Function.leftLim d.f b < Function.leftLim d.f a := h2
    rw [hlea] at *; linarith [h2]
  have hLhi_a : d.f a < d.f j0 := by simpa [α, hlea] using h1
  have hh_a : d.f j0 ≤ d.f j0 := le_rfl
  have h4' : ∀ t : I, j0 ≤ t → t < a → d.f a ≤ d.f t := by
    intro t h1 h2
    rw [← hlea]
    exact h4 t h1 h2
  obtain ⟨ℓa, hℓa_lo, hℓa_hi, hτa_ev⟩ := exists_level_near (d := d) (hf := hf)
    (j0 := j0) (s := a) hj0a ha0 ha1 (L := d.f a) (γ0 := γ0)
    (lo := (α + β) / 2) (hi := d.f j0)
    rfl hcont_a rfl h4' hloa0 hloaL hLhi_a hh_a hright_a'
    m hm1N hmRat hm_ge hmw hmw1 hθ0pos hεa
  have hlo_bL : β < (α + β) / 2 := by dsimp [α, β]; linarith [h2]
  have hLhi_b : d.f b < d.f j0 := by
    have h1' : Function.leftLim d.f a < d.f j0 := h1
    have h2' : Function.leftLim d.f b < Function.leftLim d.f a := h2
    rw [hleb] at h2'
    rw [hlea] at h2'
    linarith
  have hhi_b : (α + β) / 2 ≤ d.f j0 := by
    have h1' : Function.leftLim d.f a < d.f j0 := h1
    have h2' : Function.leftLim d.f b < Function.leftLim d.f a := h2
    rw [hlea] at h2'
    dsimp [α, β]
    linarith
  have hlo_b0 : γ0 < (γ0 + β) / 2 := by dsimp [β, γ0]; linarith [h3]
  have hlo_bL2 : (γ0 + β) / 2 < β := by dsimp [β, γ0]; linarith [h3]
  have hLhi_b2 : β < (α + β) / 2 := hlo_bL
  have hβ0 : 0 < (b : ℝ) := lt_trans ha0 (by exact_mod_cast hab)
  have hjb : 0 < (b : ℝ) := hβ0
  have h5' : ∀ t : I, j0 ≤ t → t < b → d.f b ≤ d.f t := by
    intro t h1 h2
    rw [← hleb]
    exact h5 t h1 h2
  obtain ⟨ℓb, hℓb_lo, hℓb_hi, hτb_ev⟩ := exists_level_near (d := d) (hf := hf)
    (j0 := j0) (s := b) hj0b hβ0 hb1 (L := d.f b) (γ0 := γ0)
    (lo := (γ0 + β) / 2) (hi := (α + β) / 2)
    rfl hcont_b rfl h5' hlo_b0 (by rw [← hleb]; exact hlo_bL2) (by rw [← hleb]; exact hLhi_b2) hhi_b hright_b'
    m hm1N hmRat hm_ge hmw hmw1 hθ0pos hεb
  have hℓb_lt_a : ℓb < ℓa := lt_trans hℓb_hi hℓa_lo
  let Pa : ℕ → ℕ → Prop := fun j τ =>
    m j < τ ∧ τ < d.N j ∧
    wordWalk (d.k j) (m j) ≤ ⌊d.r j * ℓa⌋ ∧
    ⌊d.r j * ℓa⌋ < wordWalk (d.k j) (m j + 1) ∧
    wordWalk (d.k j) τ = ⌊d.r j * ℓa⌋ ∧
    (∀ l : ℕ, m j < l → l < τ → wordWalk (d.k j) τ < wordWalk (d.k j) l) ∧
    |(τ : ℝ) / (d.N j : ℝ) - (a : ℝ)| < θ0
  let Pb : ℕ → ℕ → Prop := fun j τ =>
    m j < τ ∧ τ < d.N j ∧
    wordWalk (d.k j) (m j) ≤ ⌊d.r j * ℓb⌋ ∧
    ⌊d.r j * ℓb⌋ < wordWalk (d.k j) (m j + 1) ∧
    wordWalk (d.k j) τ = ⌊d.r j * ℓb⌋ ∧
    (∀ l : ℕ, m j < l → l < τ → wordWalk (d.k j) τ < wordWalk (d.k j) l) ∧
    |(τ : ℝ) / (d.N j : ℝ) - (b : ℝ)| < θ0
  have hPae : ∀ᶠ j in atTop, ∃ τ, Pa j τ := hτa_ev
  have hPbe : ∀ᶠ j in atTop, ∃ τ, Pb j τ := hτb_ev
  obtain ⟨ta, hta⟩ := exists_seq_of_eventually_exists hPae
  obtain ⟨tb, htb⟩ := exists_seq_of_eventually_exists hPbe
  have hdiff : 0 < ℓa - ℓb := by linarith
  have hrv : ∀ᶠ j in atTop, 1 < d.r j * (ℓa - ℓb) := by
    have := d.hr.eventually (eventually_gt_atTop (1 / (ℓa - ℓb)))
    filter_upwards [this] with j hj
    have hmul := mul_lt_mul_of_pos_right hj hdiff
    field_simp [hdiff.ne'] at hmul
    linarith
  filter_upwards [hta, htb, hNpos, hrpos, hrv] with j hta_j htb_j hNj hrj hrvj
  rcases hta_j with ⟨hma, htaN, hm_le_a, hva_pos, hta_val, hta_min, hta_rat⟩
  rcases htb_j with ⟨hmb, htbN, hm_le_b, hvb_pos, htb_val, htb_min, htb_rat⟩
  let va : ℤ := ⌊d.r j * ℓa⌋
  let vb : ℤ := ⌊d.r j * ℓb⌋
  have hvb_lt_va : vb < va := by
    have hvb_le : (vb : ℝ) ≤ d.r j * ℓb := Int.le_floor.mp le_rfl
    have hrvj' : 1 < d.r j * ℓa - d.r j * ℓb := by
      have := hrvj
      rw [mul_sub] at this
      exact this
    have h1Z : vb + 1 ≤ va := by
      dsimp [va]
      exact Int.le_floor.mpr (by
        push_cast
        linarith [hvb_le, hrvj'])
    omega
  have hpq : ta j ≤ tb j := by
    by_contra hnot
    have hgt : tb j < ta j := lt_of_not_ge hnot
    have := hta_min (tb j) hmb hgt
    have hta_va : wordWalk (d.k j) (ta j) = va := hta_val
    have htb_vb : wordWalk (d.k j) (tb j) = vb := htb_val
    linarith
  have hclosed : ClosedInterval (wordWalk (d.k j)) (d.N j) (ta j) (tb j) := by
    refine closedInterval_of_descents hma hpq ?_ ?_ ?_
    · rw [htb_val]
      exact hm_le_b
    · intro l hml hlta
      exact hta_min l hml hlta
    · intro l hml hltb
      exact htb_min l hml hltb
  refine ⟨ta j, tb j, hpq, htbN, hclosed, ?_, ?_⟩
  · have h1 : |(ta j : ℝ) / (d.N j : ℝ) - (a : ℝ)| < θ0 := hta_rat
    linarith [hθ0θ, hθ]
  · have h1 : |(tb j : ℝ) / (d.N j : ℝ) - (b : ℝ)| < θ0 := htb_rat
    linarith [hθ0θ, hθ]


private lemma samePoint_min_bounds {f : D 1 ℝ} (hf : RegularExcursion f) {a b t : I}
    (hab : a < b) (hmin : f a = f b ∧ ∀ s : I, a ≤ s → s ≤ b → f a ≤ f s)
    (hout : t < a ∨ b < t) : 0 < (a : ℝ) ∧ (b : ℝ) < 1 := by
  have ha_lt_b : (a : ℝ) < (b : ℝ) := (Subtype.coe_lt_coe).mpr hab
  constructor
  · by_contra hnot
    have ha0 : (a : ℝ) = 0 := le_antisymm (le_of_not_gt hnot) a.2.1
    have haI : a = (0 : I) := Subtype.ext ha0
    have hb_pos : 0 < (b : ℝ) := by linarith
    have hfb0 : f b = 0 := by rw [← hmin.1, haI, hf.zero]
    have hb_lt1 : (b : ℝ) < 1 := by
      by_contra hnot1
      have hb_eq1 : (b : ℝ) = 1 := le_antisymm b.2.2 (le_of_not_gt hnot1)
      rcases hout with hta | hbt
      · have h1 : (t : ℝ) < (a : ℝ) := (Subtype.coe_lt_coe).mpr hta
        linarith [ha0, t.2.1]
      · have h1 : (1 : ℝ) < (t : ℝ) := by
          have := (Subtype.coe_lt_coe).mpr hbt
          linarith
        linarith [t.2.2]
    have hpos := hf.pos b hb_pos hb_lt1
    have hle := hf.leftLim_le b
    linarith
  · by_contra hnot
    have hb_eq1 : (b : ℝ) = 1 := le_antisymm b.2.2 (le_of_not_gt hnot)
    have hbI : b = (1 : I) := Subtype.ext hb_eq1
    have hfa0 : f a = 0 := by rw [hmin.1, hbI, hf.one]
    have ha_pos : 0 < (a : ℝ) := by
      by_contra hnot0
      have ha0 : (a : ℝ) = 0 := le_antisymm (le_of_not_gt hnot0) a.2.1
      rcases hout with hta | hbt
      · have h1 : (t : ℝ) < 0 := by
          have := (Subtype.coe_lt_coe).mpr hta
          linarith
        linarith [t.2.1]
      · have h1 : (1 : ℝ) < (t : ℝ) := by
          have := (Subtype.coe_lt_coe).mpr hbt
          linarith
        linarith [t.2.2]
    have ha_lt1 : (a : ℝ) < 1 := by linarith
    have hpos := hf.pos a ha_pos ha_lt1
    have hle := hf.leftLim_le a
    linarith

private lemma samePoint_jump_bounds {f : D 1 ℝ} (hf : RegularExcursion f) {a b t : I}
    (hab : a < b)
    (hstore : Function.leftLim f a < f a ∧ f b = Function.leftLim f a ∧
      ∀ s : I, a ≤ s → s < b → Function.leftLim f a < f s)
    (_hout : t < a ∨ b < t) : 0 < (a : ℝ) ∧ (b : ℝ) < 1 := by
  have ha_lt_b : (a : ℝ) < (b : ℝ) := (Subtype.coe_lt_coe).mpr hab
  constructor
  · by_contra hnot
    have ha0 : (a : ℝ) = 0 := le_antisymm (le_of_not_gt hnot) a.2.1
    have haI : a = (0 : I) := Subtype.ext ha0
    have hleft0 : Function.leftLim f (0 : I) = 0 := leftLim_zero_eq_zero hf
    rw [haI, hleft0, hf.zero] at hstore
    linarith [hstore.1]
  · by_contra hnot
    have hb_eq1 : (b : ℝ) = 1 := le_antisymm b.2.2 (le_of_not_gt hnot)
    have hbI : b = (1 : I) := Subtype.ext hb_eq1
    have hlima0 : Function.leftLim f a = 0 := by
      rw [← hstore.2.1, hbI, hf.one]
    have ha_lt1 : (a : ℝ) < 1 := by linarith
    have ha_pos : 0 < (a : ℝ) := by
      by_contra hnot0
      have ha0 : (a : ℝ) = 0 := le_antisymm (le_of_not_gt hnot0) a.2.1
      have haI : a = (0 : I) := Subtype.ext ha0
      have hleft0 : Function.leftLim f (0 : I) = 0 := leftLim_zero_eq_zero hf
      rw [haI, hleft0, hf.zero] at hstore
      linarith [hstore.1]
    have hpos := hf.pos a ha_pos ha_lt1
    have hle := hf.leftLim_le a
    linarith

private lemma bounds_and_good (d : WordApprox) (hf : RegularExcursion d.f)
    {a u b t : I} (_hau : a ≤ u) (_hub : u ≤ b) (hab : a < b)
    (hsame : SamePoint d.f a b ∨ SameLoop d.f a b) (hout : t < a ∨ b < t) :
    (0 < (a : ℝ) ∧ (b : ℝ) < 1) ∧
      (∀ θ > 0, ∀ᶠ j in atTop, ∃ p q, GoodInterval d a b θ j p q) := by
  rcases hsame with hA | hL
  · rcases hA with ⟨hmin_eq, hmin_le⟩ | ⟨hlima, hab', hfb, hstrict⟩
    · have hmin : d.f a = d.f b ∧ ∀ s : I, a ≤ s → s ≤ b → d.f a ≤ d.f s :=
        ⟨hmin_eq, hmin_le⟩
      have hbnds := samePoint_min_bounds hf hab hmin hout
      refine ⟨hbnds, ?_⟩
      by_cases hst : ∀ c : I, a < c → c < b → d.f a < d.f c
      · exact case_samePoint_strict d hf hbnds.1 hab hbnds.2 hmin hst
      · push Not at hst
        obtain ⟨c, hac, hcb, hnot⟩ := hst
        have hfc : d.f c = d.f a := le_antisymm hnot (hmin.2 c hac.le hcb.le)
        exact case_samePoint_repeated d hf hbnds.1 hab hbnds.2 hac hcb hfc hmin
    · have hstore : Function.leftLim d.f a < d.f a ∧ d.f b = Function.leftLim d.f a ∧
          ∀ s : I, a ≤ s → s < b → Function.leftLim d.f a < d.f s :=
        ⟨hlima, hfb, hstrict⟩
      have hbnds := samePoint_jump_bounds hf hab hstore hout
      exact ⟨hbnds, case_samePoint_jump d hf hbnds.1 hab hbnds.2 hstore⟩
  · obtain ⟨j0, hj0a, h1, h2, h3, h4, h5⟩ := hL
    have h0j0 : 0 ≤ (j0 : ℝ) := (j0 : I).2.1
    have ha0 : 0 < (a : ℝ) := lt_of_le_of_lt h0j0 (by exact_mod_cast hj0a)
    have hb1 : (b : ℝ) < 1 := by
      by_contra hnot
      have hb_eq1 : (b : ℝ) = 1 := le_antisymm b.2.2 (le_of_not_gt hnot)
      have hbI : b = (1 : I) := Subtype.ext hb_eq1
      have hlb0 : Function.leftLim d.f b = 0 := by rw [hbI]; exact leftLim_one_eq_zero hf
      have h3' : Function.leftLim d.f j0 < 0 := by rwa [hlb0] at h3
      have hj0_0 : 0 < (j0 : ℝ) := by
        by_contra hnot0
        have hj00 : (j0 : ℝ) = 0 := le_antisymm (le_of_not_gt hnot0) h0j0
        have hleft0 := leftLim_zero_eq_zero hf
        have hj0I : j0 = (0 : I) := Subtype.ext hj00
        rw [hj0I, hleft0] at h3'
        linarith
      have hj0_1 : (j0 : ℝ) < 1 := by
        have h1 : (j0 : ℝ) < (a : ℝ) := (Subtype.coe_lt_coe).mpr hj0a
        have h2 : (a : ℝ) < (b : ℝ) := (Subtype.coe_lt_coe).mpr hab
        linarith
      have hpos := hf.pos j0 hj0_0 hj0_1
      have hle := hf.leftLim_le j0
      linarith
    exact ⟨⟨ha0, hb1⟩, case_sameLoop d hf hj0a hab hb1 h1 h2 h3 h4 h5⟩

/-- Suppose that the rescaled paths of the words `k j` converge to a regular excursion, that the functions `zn j` and
`dn j` of the positions converge to `z` and `d`, and that they satisfy the separation property for all closed
intervals. Then `z` and `d` satisfy the separation property for the limit path. -/
theorem separates_of_tendsto {f : D 1 ℝ} (hf : RegularExcursion f) {N : ℕ → ℕ} {r : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop) {k : ℕ → ℕ → ℕ}
    (hpath : Tendsto (fun j => wordPath (N j) (r j) (k j)) atTop (𝓝 f)) {z : I → ℝ} {d : I → I → ℝ}
    {zn : ℕ → ℕ → ℝ} {dn : ℕ → ℕ → ℕ → ℝ}
    (hz : ∀ (i : ℕ → ℕ) (s : I), (∀ᶠ j in atTop, i j < N j) →
      Tendsto (fun j => (i j : ℝ) / N j) atTop (𝓝 s) → Tendsto (fun j => zn j (i j)) atTop (𝓝 (z s)))
    (hd : ∀ (i l : ℕ → ℕ) (s t : I), (∀ᶠ j in atTop, i j < N j) → (∀ᶠ j in atTop, l j < N j) →
      Tendsto (fun j => (i j : ℝ) / N j) atTop (𝓝 s) → Tendsto (fun j => (l j : ℝ) / N j) atTop (𝓝 t) →
        Tendsto (fun j => dn j (i j) (l j)) atTop (𝓝 (d s t)))
    (hsep : ∀ j p q, p ≤ q → q < N j → ClosedInterval (wordWalk (k j)) (N j) p q →
      ∀ i l, p ≤ i → i ≤ q → l < N j → (l < p ∨ q < l) → zn j i - max (zn j p) (zn j q) ≤ dn j i l) :
    Separates f z d := by
  let d := wordApprox_of_tendsto hN hr hpath
  intro a u b t hpair hout
  rcases hpair with ⟨hau, hub, hsame⟩
  by_cases hab_eq : a = b
  · subst b
    have hua : u = a := le_antisymm hub hau
    subst u
    let pseq : ℕ → ℕ := fun j => clampedFloorIdx (d.N j) (a : ℝ)
    let lseq : ℕ → ℕ := fun j => clampedFloorIdx (d.N j) (t : ℝ)
    have hNpos := d.eventually_pos_N
    have hpRat : Tendsto (fun j => (pseq j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (a : ℝ)) :=
      clampedFloorIdx_ratio d.hN a.2.1 a.2.2
    have hlRat : Tendsto (fun j => (lseq j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (t : ℝ)) :=
      clampedFloorIdx_ratio d.hN t.2.1 t.2.2
    have hpN : ∀ᶠ j in atTop, pseq j < d.N j :=
      hNpos.mono (fun j hj => clampedFloorIdx_lt hj _)
    have hlN : ∀ᶠ j in atTop, lseq j < d.N j :=
      hNpos.mono (fun j hj => clampedFloorIdx_lt hj _)
    have hclosed : ∀ᶠ j in atTop,
        ClosedInterval (wordWalk (d.k j)) (d.N j) (pseq j) (pseq j) :=
      Eventually.of_forall fun j => closedInterval_of_min le_rfl rfl (fun l h1 h2 => by
        have hl : l = pseq j := by omega
        subst l
        exact le_rfl)
    have hl_out : ∀ᶠ j in atTop, lseq j < pseq j ∨ pseq j < lseq j := by
      rcases hout with hta | hat
      · have htaR : (t : ℝ) < (a : ℝ) := (Subtype.coe_lt_coe).mpr hta
        exact (eventually_lt_of_tendsto_lt hNpos hlRat hpRat htaR).mono (fun j h => Or.inl h)
      · have hatR : (a : ℝ) < (t : ℝ) := (Subtype.coe_lt_coe).mpr hat
        exact (eventually_lt_of_tendsto_lt hNpos hpRat hlRat hatR).mono (fun j h => Or.inr h)
    have hmem : ∀ᶠ j in atTop, pseq j ≤ pseq j ∧ pseq j ≤ pseq j :=
      Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩
    exact limit_ineq_of_sequences d hz hd hsep
      (Eventually.of_forall fun _ => le_rfl) hpN hmem hlN hl_out hclosed
      hpRat hpRat hpRat hlRat
  · have hab : a < b := lt_of_le_of_ne (le_trans hau hub) hab_eq
    have hbg := bounds_and_good d hf hau hub hab hsame hout
    rcases hbg with ⟨hbnds, hgood⟩
    have hb1I : b < (1 : I) := (Subtype.coe_lt_coe).mp hbnds.2
    have hdiag := diagonal_pair
      (Q := fun j p q => p ≤ q ∧ q < d.N j ∧
        ClosedInterval (wordWalk (d.k j)) (d.N j) p q)
      (C := fun j p q ε =>
        |(p : ℝ) / (d.N j : ℝ) - (a : ℝ)| < ε ∧
          |(q : ℝ) / (d.N j : ℝ) - (b : ℝ)| < ε)
      (by
        intro ε hε
        filter_upwards [hgood ε hε] with j h
        rcases h with ⟨p, q, hpq, hqN, hcl, hpa, hqb⟩
        exact ⟨p, q, ⟨hpq, hqN, hcl⟩, ⟨hpa, hqb⟩⟩)
      (by
        intro j p q ε δ hle hεδ
        exact ⟨lt_of_lt_of_le hle.1 hεδ, lt_of_lt_of_le hle.2 hεδ⟩)
    obtain ⟨p, q, hQev, hCev⟩ := hdiag
    have hp_lim : Tendsto (fun j => (p j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (a : ℝ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hCev (ε / 2) (half_pos hε)] with j hj
      simpa [Real.dist_eq] using lt_of_lt_of_le hj.1 (by linarith : ε / 2 ≤ ε)
    have hq_lim : Tendsto (fun j => (q j : ℝ) / (d.N j : ℝ)) atTop (𝓝 (b : ℝ)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hCev (ε / 2) (half_pos hε)] with j hj
      simpa [Real.dist_eq] using lt_of_lt_of_le hj.2 (by linarith : ε / 2 ≤ ε)
    have hQ1 : ∀ᶠ j in atTop, p j ≤ q j := hQev.mono (fun j h => h.1)
    have hQ2 : ∀ᶠ j in atTop, q j < d.N j := hQev.mono (fun j h => h.2.1)
    have hQcl : ∀ᶠ j in atTop,
        ClosedInterval (wordWalk (d.k j)) (d.N j) (p j) (q j) :=
      hQev.mono (fun j h => h.2.2)
    obtain ⟨i, l, hi_mem, hiN, hlN, hl_out, hi_lim, hl_lim⟩ :=
      exists_choice_indices d.hN hab hau hub hout hb1I hQ1 hQ2 hp_lim hq_lim
    exact limit_ineq_of_sequences d hz hd hsep hQ1 hQ2 hi_mem hlN hl_out hQcl
      hp_lim hq_lim hi_lim hl_lim


end LevyMaps
