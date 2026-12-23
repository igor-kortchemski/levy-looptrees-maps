module

public import LevyMaps.Proofs.Looptree.PathVariance
public import BGW.Skorokhod.JumpMatching
public import BGW.Skorokhod.Tightness

/-!
# Equicontinuity of the looptree distances along a converging sequence of paths
-/

@[expose] public section

namespace LevyMaps

open Filter Topology BGW.Skorokhod
open Set
open scoped unitInterval

private lemma codeModulus_pathImage_nonempty {f : D 1 ℝ} {s t : I} (hst : s ≤ t) :
    (f '' Icc s t).Nonempty :=
  ⟨f s, s, ⟨le_rfl, hst⟩, rfl⟩

private lemma codeModulus_pathImage_bddBelow (f : D 1 ℝ) (s t : I) :
    BddBelow (f '' Icc s t) := by
  obtain ⟨C, hC⟩ := Metric.isBounded_range_iff.mp (isBounded_range f)
  refine ⟨f 0 - C, ?_⟩
  rintro y ⟨u, _, rfl⟩
  have hd : dist (f u) (f 0) ≤ C := hC u 0
  rw [Real.dist_eq] at hd
  linarith [(abs_le.mp hd).1]

private lemma codeModulus_pathInf_le {f : D 1 ℝ} {s t u : I} (hu : u ∈ Icc s t) :
    pathInf f s t ≤ f u := by
  unfold pathInf
  exact csInf_le (codeModulus_pathImage_bddBelow f s t) ⟨u, hu, rfl⟩

private lemma codeModulus_le_pathInf {f : D 1 ℝ} {s t : I} (hst : s ≤ t) {c : ℝ}
    (hc : ∀ u ∈ Icc s t, c ≤ f u) : c ≤ pathInf f s t := by
  unfold pathInf
  apply le_csInf (codeModulus_pathImage_nonempty hst)
  rintro y ⟨u, hu, rfl⟩
  exact hc u hu

/-- On a closed block whose half-open carrier has oscillation less than `η`, the looptree
distance between two points of the closed block is at most `2 max 1 a η`. -/
private lemma codeModulus_piece_bound {h : D 1 ℝ} (hh : NoNegJump h) {a : ℝ} (ha : 0 ≤ a)
    {r : ℕ} {τ : Fin (r + 1) → ℝ} {i : Fin r} {η : ℝ}
    (hosc : ∀ u v : I, τ i.castSucc ≤ (u : ℝ) → (u : ℝ) < τ i.succ →
      τ i.castSucc ≤ (v : ℝ) → (v : ℝ) < τ i.succ → |h u - h v| < η)
    {s t : I} (hst : s < t) (hsl : τ i.castSucc ≤ (s : ℝ))
    (htr : (t : ℝ) ≤ τ i.succ) :
    pathLoopDist a h s t ≤ 2 * max 1 a * η := by
  have htpos : (0 : I) < t := lt_of_le_of_lt (bot_le : (0 : I) ≤ s) hst
  have hnebot : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨(0 : I), htpos⟩
  have hleft_of_lt : ∀ v : I, s ≤ v → v < t → h v - η ≤ Function.leftLim h t := by
    intro v hsv hvt
    apply ge_of_tendsto (hx := hnebot) ((isCadlag h).tendsto_nhdsLT_leftLim t)
    filter_upwards [Ioo_mem_nhdsLT hvt] with w hw
    have hv_blk : τ i.castSucc ≤ (v : ℝ) ∧ (v : ℝ) < τ i.succ :=
      ⟨hsl.trans hsv, lt_of_lt_of_le hvt htr⟩
    have hw_blk : τ i.castSucc ≤ (w : ℝ) ∧ (w : ℝ) < τ i.succ :=
      ⟨hv_blk.1.trans hw.1.le, lt_of_lt_of_le hw.2 htr⟩
    have hlow := (abs_lt.mp (hosc v w hv_blk.1 hv_blk.2 hw_blk.1 hw_blk.2)).2
    linarith
  have hlt_below_inf : ∀ v : I, s ≤ v → v < t → h v - η ≤ pathInf h s t := by
    intro v hsv hvt
    apply codeModulus_le_pathInf hst.le
    intro u hu
    by_cases hut : u < t
    · have hv_blk : τ i.castSucc ≤ (v : ℝ) ∧ (v : ℝ) < τ i.succ :=
        ⟨hsl.trans hsv, lt_of_lt_of_le hvt htr⟩
      have hu_blk : τ i.castSucc ≤ (u : ℝ) ∧ (u : ℝ) < τ i.succ :=
        ⟨hsl.trans hu.1, lt_of_lt_of_le hut htr⟩
      have hlow := (abs_lt.mp (hosc v u hv_blk.1 hv_blk.2 hu_blk.1 hu_blk.2)).2
      linarith
    · have hut_eq : u = t := le_antisymm hu.2 (le_of_not_gt hut)
      rw [hut_eq]
      exact (hleft_of_lt v hsv hvt).trans (hh t)
  have hs_bound : h s ≤ pathInf h s t + η := by
    have h := hlt_below_inf s le_rfl hst
    linarith
  have hlim_bound : Function.leftLim h t ≤ pathInf h s t + η := by
    apply le_of_tendsto (hx := hnebot) ((isCadlag h).tendsto_nhdsLT_leftLim t)
    filter_upwards [Ioo_mem_nhdsLT hst] with v hv
    have h := hlt_below_inf v hv.1.le hv.2
    linarith
  have hkey : h s + Function.leftLim h t - 2 * pathInf h s t ≤ 2 * η := by
    linarith
  have hhmax : 0 ≤ max 1 a := le_trans zero_le_one (le_max_left 1 a)
  calc
    pathLoopDist a h s t ≤ max 1 a * (h s + Function.leftLim h t - 2 * pathInf h s t) :=
      NoNegJump.pathLoopDist_le hh ha hst
    _ ≤ max 1 a * (2 * η) := mul_le_mul_of_nonneg_left hkey hhmax
    _ = 2 * max 1 a * η := by ring

/-- Every point of `[τ 0, τ (Fin.last r))` lies in the half-open block starting at some
partition index. -/
private lemma codeModulus_exists_partition_block :
    ∀ {r : ℕ} (τ : Fin (r + 1) → ℝ), StrictMono τ →
      ∀ {x : ℝ}, τ 0 ≤ x → x < τ (Fin.last r) →
        ∃ i : Fin r, τ i.castSucc ≤ x ∧ x < τ i.succ
  | 0, τ, _, x, hx0, hx1 => by
      have hlast : Fin.last 0 = (0 : Fin 1) := rfl
      rw [hlast] at hx1
      linarith
  | r + 1, τ, hmono, x, hx0, hx1 => by
      let pen : Fin (r + 2) := Fin.castSucc (Fin.last r)
      by_cases hxpen : x < τ pen
      · let τ' : Fin (r + 1) → ℝ := fun j => τ j.castSucc
        have hmono' : StrictMono τ' := hmono.comp Fin.strictMono_castSucc
        have hx0' : τ' 0 ≤ x := by
          simpa [τ'] using hx0
        have hx1' : x < τ' (Fin.last r) := by
          simpa [τ', pen] using hxpen
        obtain ⟨i, h1, h2⟩ := codeModulus_exists_partition_block τ' hmono' hx0' hx1'
        refine ⟨i.castSucc, ?_, ?_⟩
        · simpa [τ'] using h1
        · have hsucc : (Fin.castSucc i).succ = (i.succ).castSucc := by
            ext
            simp [Fin.val_succ]
          have h2' : x < τ ((i.succ).castSucc) := by
            simpa [τ'] using h2
          rw [hsucc]
          exact h2'
      · have hxpen' : τ pen ≤ x := le_of_not_gt hxpen
        refine ⟨Fin.last r, ?_, ?_⟩
        · simpa [pen] using hxpen'
        · have hlastsucc : (Fin.last r : Fin (r + 1)).succ = Fin.last (r + 1) := by
            ext
            simp
          simpa [hlastsucc] using hx1

/-- Along a sequence of paths without negative jumps that converges for the Skorokhod topology, even to a
discontinuous path, the looptree distances are asymptotically uniformly equicontinuous. -/
theorem exists_eventually_pathLoopDist_le {g : ℕ → D 1 ℝ} {f : D 1 ℝ} (hg : Tendsto g atTop (𝓝 f))
    (hjump : ∀ n, NoNegJump (g n)) {a : ℝ} (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ᶠ n in atTop, ∀ s t : I, |(s : ℝ) - t| ≤ δ → pathLoopDist a (g n) s t ≤ ε := by
  have hc : (0 : ℝ) < max 1 a := lt_of_lt_of_le zero_lt_one (le_max_left 1 a)
  let η : ℝ := ε / (4 * max 1 a)
  have hη : 0 < η := by
    dsimp [η]
    positivity
  obtain ⟨d, hd0, hd1, hmod⟩ :=
    exists_uniform_cadlagModulus_of_isCompact (A := Set.insert f (Set.range g))
      hg.isCompact_insert_range (by norm_num : (0 : ℝ) < 1) (by positivity : 0 < η / 2)
  have hmul : 2 * max 1 a * η = ε / 2 := by
    dsimp [η]
    field_simp [hc.ne']
    ring
  refine ⟨d, hd0, ?_⟩
  apply Filter.Eventually.of_forall
  intro n
  have hmodn : cadlagModulus (g n) d ≤ η / 2 :=
    hmod (g n) (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
  have hmodlt : cadlagModulus (g n) d < η := by linarith
  obtain ⟨r, τ, hτ0, hτlast, hτmono, hτgap, hτosc⟩ :=
    exists_partition_of_cadlagModulus_lt (g n) hd0 hd1 hmodlt
  have hosc : ∀ (i : Fin r) (s u : I), τ i.castSucc ≤ (s : ℝ) → (s : ℝ) < τ i.succ →
      τ i.castSucc ≤ (u : ℝ) → (u : ℝ) < τ i.succ → |g n s - g n u| < η := by
    intro i s u hs1 hs2 hu1 hu2
    simpa only [Real.dist_eq] using hτosc i s u hs1 hs2 hu1 hu2
  have hpiece : ∀ (i : Fin r) (s t : I), s < t → τ i.castSucc ≤ (s : ℝ) →
      (t : ℝ) ≤ τ i.succ → pathLoopDist a (g n) s t ≤ ε / 2 := by
    intro i s t hst hsl htr
    have hb := codeModulus_piece_bound (hjump n) ha (hosc i) hst hsl htr
    rwa [hmul] at hb
  obtain ⟨dist0, hdist0⟩ := NoNegJump.exists_pathLoopDist (hjump n) ha
  have hself : ∀ x : I, pathLoopDist a (g n) x x = 0 := by
    intro x
    rw [← hdist0]
    exact dist0.self x
  have hcomm : ∀ x y : I, pathLoopDist a (g n) x y = pathLoopDist a (g n) y x := by
    intro x y
    rw [← hdist0]
    exact dist0.comm x y
  have htri : ∀ x y z : I, pathLoopDist a (g n) x z ≤
      pathLoopDist a (g n) x y + pathLoopDist a (g n) y z := by
    intro x y z
    rw [← hdist0]
    exact dist0.triangle x y z
  have hbound : ∀ s t : I, s < t → |(s : ℝ) - (t : ℝ)| ≤ d →
      pathLoopDist a (g n) s t ≤ ε := by
    intro s t hst hst_abs
    have hdiff : (t : ℝ) - (s : ℝ) ≤ d := by
      have hle : (s : ℝ) ≤ (t : ℝ) := le_of_lt hst
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hst_abs
      linarith
    have hs0 : τ 0 ≤ (s : ℝ) := by
      rw [hτ0]
      exact s.2.1
    have hs1 : (s : ℝ) < τ (Fin.last r) := by
      rw [hτlast]
      have hstR : (s : ℝ) < (t : ℝ) := hst
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      linarith
    obtain ⟨i, hsil, hsiu⟩ := codeModulus_exists_partition_block τ hτmono hs0 hs1
    by_cases htle : (t : ℝ) ≤ τ i.succ
    · have hpi := hpiece i s t hst hsil htle
      linarith
    · have htgt : τ i.succ < (t : ℝ) := lt_of_not_ge htle
      have hj_lt : i.1 + 1 < r := by
        by_contra hnot
        have hle : i.1 + 1 ≤ r := by omega
        have heq : i.1 + 1 = r := le_antisymm hle (by omega)
        have hsucc_eq : i.succ = Fin.last r := by
          ext
          simp [Fin.val_succ, heq]
        have hτsucc : τ i.succ = 1 := by
          rw [hsucc_eq, hτlast]
        have ht_gt_one : (1 : ℝ) < (t : ℝ) := by
          linarith
        linarith [t.2.2]
      let j : Fin r := ⟨i.1 + 1, hj_lt⟩
      have hjc : j.castSucc = i.succ := by
        ext
        simp [j, Fin.val_succ]
      have hgapj : d < τ j.succ - τ i.succ := by
        have hg := hτgap j
        rwa [hjc] at hg
      have ht_lt_next : (t : ℝ) < τ j.succ := by
        have hbs : (0 : ℝ) < τ i.succ - (s : ℝ) := sub_pos.mpr hsiu
        linarith
      have hb0 : 0 ≤ τ i.succ := by
        have hs0R : (0 : ℝ) ≤ (s : ℝ) := s.2.1
        linarith
      have hb1 : τ i.succ ≤ 1 := by
        have hle_last : i.succ ≤ Fin.last r := Fin.le_last i.succ
        have hmono_last := hτmono.monotone hle_last
        rw [hτlast] at hmono_last
        exact hmono_last
      let b : I := ⟨τ i.succ, hb0, hb1⟩
      have hsb : s < b := by
        change (s : ℝ) < τ i.succ
        exact hsiu
      have hbt : b < t := by
        change τ i.succ < (t : ℝ)
        exact htgt
      have hpiece1 : pathLoopDist a (g n) s b ≤ ε / 2 :=
        hpiece i s b hsb hsil le_rfl
      have hpiece2 : pathLoopDist a (g n) b t ≤ ε / 2 := by
        apply hpiece j b t hbt
        · simp [b, hjc]
        · exact le_of_lt ht_lt_next
      calc
        pathLoopDist a (g n) s t ≤
            pathLoopDist a (g n) s b + pathLoopDist a (g n) b t := htri s b t
        _ ≤ ε / 2 + ε / 2 := add_le_add hpiece1 hpiece2
        _ = ε := by ring
  intro s t hst_abs
  by_cases hst_eq : s = t
  · subst t
    rw [hself s]
    exact le_of_lt hε
  · rcases lt_or_gt_of_ne hst_eq with hlt | hgt
    · exact hbound s t hlt hst_abs
    · rw [hcomm s t]
      have hts_abs : |(t : ℝ) - (s : ℝ)| ≤ d := by
        rwa [abs_sub_comm]
      exact hbound t s hgt hts_abs

end LevyMaps
