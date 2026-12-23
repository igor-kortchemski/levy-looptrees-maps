module

public import LevyMaps.Proofs.Levy.PieceHolder
public import LevyMaps.Proofs.Looptree.PathDistance

/-!
# The looptree distance of a path with small oscillation outside few times
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal ENNReal unitInterval

private lemma nhdsLT_neBot_of_pos_path {r : I} (hr : (0 : I) < r) : NeBot (𝓝[<] r) := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Iio'
    (Set.Iio_nonempty.mpr (not_isMin_iff.mpr ⟨(0 : I), hr⟩))]
  exact Set.mem_Iic.mpr le_rfl

private lemma le_pathInf_of_forall_le {f : D 1 ℝ} {s t : I} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ pathInf f s t := by
  unfold pathInf
  apply le_csInf
  · exact ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩
  · rintro y ⟨u, hu, rfl⟩
    exact hc u hu

private lemma pathLoopDist_le_three_mul_of_no_point {f : D 1 ℝ} (hf : NoNegJump f)
    {s t v w : I} (hsv : s ≤ v) (hvw : v < w) (hwt : w ≤ t)
    {J : Finset I} {x : ℝ}
    (hsep : ∀ u y : I, s ≤ u → u ≤ y → y ≤ t →
      (∀ j ∈ J, ¬ (u < j ∧ j ≤ y)) → |f y - f u| ≤ x)
    (hno : ∀ j ∈ J, ¬ (v < j ∧ j < w)) :
    pathLoopDist 1 f v w ≤ 3 * x := by
  have hpoint : ∀ y : I, v ≤ y → y < w → |f y - f v| ≤ x := by
    intro y hvy hyw
    apply hsep v y hsv hvy (hyw.le.trans hwt)
    intro j hj hcon
    exact hno j hj ⟨hcon.1, lt_of_le_of_lt hcon.2 hyw⟩
  have htend : Tendsto (fun y : I => f y - f v) (𝓝[<] w)
      (𝓝 (Function.leftLim f w - f v)) :=
    ((isCadlag f).tendsto_nhdsLT_leftLim w).sub tendsto_const_nhds
  have hev : ∀ᶠ y in 𝓝[<] w, |f y - f v| ≤ x := by
    filter_upwards [Ioo_mem_nhdsLT hvw] with y hy
    exact hpoint y hy.1.le hy.2
  have hwpos : (0 : I) < w := lt_of_le_of_lt (bot_le.trans hsv) hvw
  let _ := nhdsLT_neBot_of_pos_path hwpos
  have habs : |Function.leftLim f w - f v| ≤ x :=
    le_of_tendsto htend.abs hev
  have hinf : f v - x ≤ pathInf f v w := by
    apply le_pathInf_of_forall_le hvw.le
    intro y hy
    rcases lt_or_eq_of_le hy.2 with hyw | hyw_eq
    · linarith [(abs_le.mp (hpoint y hy.1 hyw)).1]
    · rw [hyw_eq]
      have hleft : f v - x ≤ Function.leftLim f w := by
        linarith [(abs_le.mp habs).1]
      exact hleft.trans (hf w)
  have hmain := NoNegJump.pathLoopDist_le hf (a := 1) zero_le_one hvw
  simp only [max_self, one_mul] at hmain
  have hright : Function.leftLim f w ≤ f v + x := by
    linarith [(abs_le.mp habs).2]
  linarith

private lemma pathLoopDist_le_of_card {f : D 1 ℝ} (hf : NoNegJump f)
    (htri : ∀ x y z : I, pathLoopDist 1 f x z ≤
      pathLoopDist 1 f x y + pathLoopDist 1 f y z)
    {s t : I} {J : Finset I} {x : ℝ}
    (hsep : ∀ u y : I, s ≤ u → u ≤ y → y ≤ t →
      (∀ j ∈ J, ¬ (u < j ∧ j ≤ y)) → |f y - f u| ≤ x) :
    ∀ (m : ℕ) (v w : I), s ≤ v → v < w → w ≤ t →
      (J.filter (fun j => v < j ∧ j < w)).card = m →
      pathLoopDist 1 f v w ≤ 3 * (m + 1) * x := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro v w hsv hvw hwt hcard
    by_cases hm : m = 0
    · have hcard0 : (J.filter (fun j => v < j ∧ j < w)).card = 0 := by
        rw [hcard, hm]
      have hbase : pathLoopDist 1 f v w ≤ 3 * x := by
        apply pathLoopDist_le_three_mul_of_no_point hf hsv hvw hwt hsep
        intro j hj hbetween
        have hmem : j ∈ J.filter (fun j => v < j ∧ j < w) :=
          Finset.mem_filter.mpr ⟨hj, hbetween⟩
        have hpos : 0 < (J.filter (fun j => v < j ∧ j < w)).card :=
          Finset.card_pos.mpr ⟨j, hmem⟩
        rw [hcard0] at hpos
        exact Nat.lt_irrefl 0 hpos
      simpa [hm] using hbase
    · have hpos : 0 < m := Nat.pos_of_ne_zero hm
      have hpos' : 0 < (J.filter (fun j => v < j ∧ j < w)).card := hcard ▸ hpos
      obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos'
      have hpJ : p ∈ J := (Finset.mem_filter.mp hp).1
      have hpvw : v < p ∧ p < w := (Finset.mem_filter.mp hp).2
      let Jvp := J.filter (fun j => v < j ∧ j < p)
      let Jpw := J.filter (fun j => p < j ∧ j < w)
      have hdecomp : J.filter (fun j => v < j ∧ j < w) = insert p (Jvp ∪ Jpw) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_union, Jvp, Jpw]
        constructor
        · rintro ⟨hjJ, hvj, hjw⟩
          rcases lt_trichotomy j p with hjp | rfl | hpj
          · exact Or.inr (Or.inl ⟨hjJ, hvj, hjp⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hjJ, hpj, hjw⟩)
        · rintro (rfl | ⟨hjJ, hvj, hjp⟩ | ⟨hjJ, hpj, hjw⟩)
          · exact ⟨hpJ, hpvw.1, hpvw.2⟩
          · exact ⟨hjJ, hvj, hjp.trans hpvw.2⟩
          · exact ⟨hjJ, hpvw.1.trans hpj, hjw⟩
      have hpnot : p ∉ Jvp ∪ Jpw := by
        intro hmem
        rcases Finset.mem_union.mp hmem with h | h
        · exact lt_irrefl p (Finset.mem_filter.mp h).2.2
        · exact lt_irrefl p (Finset.mem_filter.mp h).2.1
      have hdisj : Disjoint Jvp Jpw := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        have h1 : j < p := (Finset.mem_filter.mp hj1).2.2
        have h2 : p < j := (Finset.mem_filter.mp hj2).2.1
        exact lt_asymm h1 h2
      have hcard_decomp : m = Jvp.card + Jpw.card + 1 := by
        calc m = (J.filter (fun j => v < j ∧ j < w)).card := hcard.symm
          _ = (insert p (Jvp ∪ Jpw)).card := by rw [hdecomp]
          _ = (Jvp ∪ Jpw).card + 1 := Finset.card_insert_of_notMem hpnot
          _ = Jvp.card + Jpw.card + 1 := by rw [Finset.card_union_of_disjoint hdisj]
      have hm1 : Jvp.card < m := by omega
      have hm2 : Jpw.card < m := by omega
      have h1 : pathLoopDist 1 f v p ≤ 3 * (Jvp.card + 1) * x :=
        ih Jvp.card hm1 v p hsv hpvw.1 (hpvw.2.le.trans hwt) rfl
      have h2 : pathLoopDist 1 f p w ≤ 3 * (Jpw.card + 1) * x :=
        ih Jpw.card hm2 p w (hsv.trans hpvw.1.le) hpvw.2 hwt rfl
      have hcoeff : 3 * ((Jvp.card : ℝ) + 1) * x +
          3 * ((Jpw.card : ℝ) + 1) * x = 3 * ((m : ℝ) + 1) * x := by
        have hmR : (m : ℝ) = (Jvp.card : ℝ) + (Jpw.card : ℝ) + 1 := by
          exact_mod_cast hcard_decomp
        rw [hmR]
        ring
      linarith [h1, h2, htri v p w, hcoeff]

/-- A path without negative jumps, with small oscillation outside few times, has a looptree distance which is Hölder in
time: a jump does not contribute, because the path along its loop can avoid it. -/
theorem PieceHolder.exists_pathLoopDist_le {f : D 1 ℝ} (hf : NoNegJump f) {a : ℝ} (ha : 0 < a) (h : PieceHolder f a) :
    ∃ C : ℝ, 0 < C ∧ ∀ s t : I, pathLoopDist 1 f s t ≤ C * |(t : ℝ) - s| ^ a := by
  obtain ⟨N, C₀, hC₀⟩ := h
  obtain ⟨d, hd⟩ := NoNegJump.exists_pathLoopDist (a := 1) hf zero_le_one
  have htri : ∀ x y z : I, pathLoopDist 1 f x z ≤
      pathLoopDist 1 f x y + pathLoopDist 1 f y z := by
    intro x y z
    simpa [hd] using d.triangle x y z
  have hcomm : ∀ x y : I, pathLoopDist 1 f x y = pathLoopDist 1 f y x := by
    intro x y
    simpa [hd] using d.comm x y
  have hself : ∀ x : I, pathLoopDist 1 f x x = 0 := by
    intro x
    simpa [hd] using d.self x
  let C : ℝ := 3 * ((N : ℝ) + 1) * |C₀| + 1
  refine ⟨C, ?_, ?_⟩
  · have hprod : 0 ≤ 3 * ((N : ℝ) + 1) * |C₀| := by positivity
    dsimp [C]
    linarith
  intro s t
  have key : ∀ u v : I, u < v → pathLoopDist 1 f u v ≤ C * |(v : ℝ) - u| ^ a := by
    intro u v huv
    obtain ⟨J, hJcard, hsep⟩ := hC₀ u v huv.le
    let x : ℝ := C₀ * ((v : ℝ) - u) ^ a
    have hx_nonneg : 0 ≤ x := by
      have h0 := hsep u u le_rfl le_rfl huv.le (by
        intro j hj hcon
        exact not_lt_of_ge hcon.2 hcon.1)
      simpa [x] using h0
    have hJ := pathLoopDist_le_of_card hf htri hsep
      (J.filter (fun j => u < j ∧ j < v)).card u v le_rfl huv le_rfl rfl
    have hm : (J.filter (fun j => u < j ∧ j < v)).card ≤ N :=
      (Finset.card_filter_le _ _).trans hJcard
    have hmR : ((J.filter (fun j => u < j ∧ j < v)).card : ℝ) + 1 ≤ (N : ℝ) + 1 := by
      exact_mod_cast (Nat.succ_le_succ hm :
        (J.filter (fun j => u < j ∧ j < v)).card + 1 ≤ N + 1)
    have hbound_x : pathLoopDist 1 f u v ≤ 3 * ((N : ℝ) + 1) * x := by
      have hJ' : pathLoopDist 1 f u v ≤
          3 * (((J.filter (fun j => u < j ∧ j < v)).card : ℝ) + 1) * x := by
        simpa using hJ
      calc pathLoopDist 1 f u v ≤
            3 * (((J.filter (fun j => u < j ∧ j < v)).card : ℝ) + 1) * x := hJ'
        _ ≤ 3 * ((N : ℝ) + 1) * x :=
            mul_le_mul_of_nonneg_right (by nlinarith) hx_nonneg
    have huvR : (u : ℝ) < (v : ℝ) := huv
    have hpow_nonneg : 0 ≤ ((v : ℝ) - u) ^ a :=
      Real.rpow_nonneg (le_of_lt (sub_pos.mpr huvR)) a
    calc pathLoopDist 1 f u v ≤ 3 * ((N : ℝ) + 1) * x := hbound_x
      _ = 3 * ((N : ℝ) + 1) * (C₀ * ((v : ℝ) - u) ^ a) := rfl
      _ ≤ 3 * ((N : ℝ) + 1) * (|C₀| * ((v : ℝ) - u) ^ a) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (le_abs_self C₀) hpow_nonneg)
              (by positivity)
      _ = (3 * ((N : ℝ) + 1) * |C₀|) * ((v : ℝ) - u) ^ a := by ring
      _ ≤ (3 * ((N : ℝ) + 1) * |C₀| + 1) * ((v : ℝ) - u) ^ a := by
            nlinarith [hpow_nonneg]
      _ = C * |(v : ℝ) - u| ^ a := by
            dsimp [C]
            rw [abs_of_pos (sub_pos.mpr huvR)]
  rcases lt_trichotomy s t with hst | hEq | hts
  · exact key s t hst
  · subst t
    rw [hself s]
    have hz : |(s : ℝ) - s| ^ a = 0 := by
      rw [sub_self, abs_zero, Real.zero_rpow ha.ne']
    rw [hz, mul_zero]
  · rw [hcomm s t]
    have hts' := key t s hts
    rw [abs_sub_comm ((s : ℝ)) ((t : ℝ))] at hts'
    exact hts'

end LevyMaps
