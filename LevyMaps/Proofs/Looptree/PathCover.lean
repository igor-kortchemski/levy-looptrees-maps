module

public import LevyMaps.Proofs.Levy.Oscillation
public import LevyMaps.Proofs.Looptree.PathDistance

/-!
# From covers of the path to covers of its looptree
-/

@[expose] public section

namespace LevyMaps

open Set BGW.Skorokhod
open scoped unitInterval

open Filter Topology
open scoped Topology


private lemma exists_fin_lt {τ : ℕ → ℝ} {x : ℝ} :
    ∀ {m : ℕ}, τ 0 ≤ x → x < τ m →
      ∃ i : Fin m, τ i.1 ≤ x ∧ x < τ (i.1 + 1)
  | 0, h0, hlt => (not_lt_of_ge h0 hlt).elim
  | m + 1, h0, hlt => by
      by_cases hxm : x < τ m
      · obtain ⟨i, h1, h2⟩ := exists_fin_lt (τ := τ) h0 hxm
        exact ⟨i.castSucc, h1, h2⟩
      · exact ⟨Fin.last m, le_of_not_gt hxm, hlt⟩

private lemma oscCover_nonneg_r {f : D 1 ℝ} {r : ℝ} {m : ℕ} (h : OscCover f r m) :
    0 ≤ r := by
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

private lemma pathImage_bddBelow (f : D 1 ℝ) (s t : I) : BddBelow (f '' Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma pathImage_nonempty {f : D 1 ℝ} {s t : I} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty :=
  ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

private lemma pathInf_le {f : D 1 ℝ} {s t u : I} (hu : u ∈ Icc s t) :
    pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (pathImage_bddBelow f s t) ⟨u, hu, rfl⟩

private lemma le_pathInf {f : D 1 ℝ} {s t : I} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ pathInf f s t := by
  unfold pathInf
  apply le_csInf (pathImage_nonempty hst)
  rintro y ⟨u, hu, rfl⟩
  exact hc u hu

private lemma nhdsLT_neBot_of_pos_path {r : I} (hr : (0 : I) < r) : NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

private lemma f_add_leftLim_sub_pathInf_le {f : D 1 ℝ} {τ : ℕ → ℝ} {r : ℝ}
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
    apply le_pathInf hst.le
    intro u hu
    have hupiece := hpiece u hu
    have habs := hosc s u hs hstau hupiece.1 hupiece.2
    have hle := (abs_le.mp habs).2
    linarith
  have hlim_inf : Function.leftLim f t - 2 * r ≤ pathInf f s t := by
    have htpos : (0 : I) < t := lt_of_le_of_lt (bot_le : (0 : I) ≤ s) hst
    have oscCoverNeBot : NeBot (𝓝[<] t) := nhdsLT_neBot_of_pos_path htpos
    have htend : Tendsto (fun v : I => f v - 2 * r) (𝓝[<] t)
        (𝓝 (Function.leftLim f t - 2 * r)) :=
      ((isCadlag f).tendsto_nhdsLT_leftLim t).sub tendsto_const_nhds
    apply le_of_tendsto htend
    filter_upwards [Ioo_mem_nhdsLT hst] with v hv
    have hvpiece1 : τ i ≤ (v : ℝ) :=
      hs.trans (le_of_lt (show (s : ℝ) < (v : ℝ) from hv.1))
    have hvpiece2 : (v : ℝ) < τ (i + 1) := lt_trans hv.2 httau
    apply le_pathInf hst.le
    intro u hu
    have hupiece := hpiece u hu
    have habs := hosc v u hvpiece1 hvpiece2 hupiece.1 hupiece.2
    have hle := (abs_le.mp habs).2
    linarith
  linarith

/-- If `[0,1)` is a union of `m` intervals on which the path oscillates by at most `2 r`, then `[0,1]` is a
union of `m + 1` sets of diameter at most `4 max(1,a) r` for the looptree distance. -/
theorem OscCover.exists_pathLoopDist_cover {f : D 1 ℝ} (hf : NoNegJump f) {a : ℝ} (ha : 0 ≤ a) {r : ℝ}
    {m : ℕ} (h : OscCover f r m) :
    ∃ c : Fin (m + 1) → Set I, (⋃ i, c i) = univ ∧
      ∀ i, ∀ s ∈ c i, ∀ t ∈ c i, pathLoopDist a f s t ≤ 4 * max 1 a * r := by
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (f := f) (a := a) hf ha
  have hr : 0 ≤ r := oscCover_nonneg_r h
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
  refine ⟨c, ?_, ?_⟩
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
      obtain ⟨i, hi1, hi2⟩ := exists_fin_lt (τ := τ) hx0 hxm
      refine ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, ?_⟩
      have him : i.1 < m := i.2
      simp [c, him, hi1, hi2]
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
          f_add_leftLim_sub_pathInf_le (f := f) (τ := τ) (r := r) (i := i.1)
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

end LevyMaps
