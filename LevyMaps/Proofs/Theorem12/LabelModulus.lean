module

public import LevyMaps.Proofs.Labels.MomentChaining
public import LevyMaps.Proofs.Theorem12.LabelledWord
public import LevyMaps.Proofs.Theorem12.RotatedOscillation
public import LevyMaps.Proofs.Theorem12.WordLabelMoments
public import LevyMaps.Proofs.Theorem12.WordModulus

/-!
# Uniform modulus of the labels of a random word
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped unitInterval

variable {N : ℕ → ℕ} {r : ℕ → ℝ} {ν : ∀ j, Measure (Fin (N j) → ℕ)} [∀ j, IsProbabilityMeasure (ν j)]
  [∀ j, IsProbabilityMeasure (arrangedLaw (ν j))]

private lemma abs_labelBridge_value_le_aux {k : ℕ}
    (b : BGW.RandomMaps.LabelBridge k) (j : Fin (k + 1)) : |b.value j| ≤ (k : ℤ) := by
  have lower : ∀ j : Fin (k + 1), -(j.1 : ℤ) ≤ b.value j := by
    intro j
    induction j using Fin.induction with
    | zero => simp [b.start]
    | succ j ih =>
      have h := b.step j
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  have upper : ∀ j : Fin (k + 1), b.value j ≤ (k : ℤ) - j.1 := by
    intro j
    induction j using Fin.reverseInduction with
    | last => simp [b.finish]
    | cast j ih =>
      have h := b.step j
      simp only [Fin.val_succ, Fin.val_castSucc] at *
      omega
  have hlow := lower j
  have hup := upper j
  have hj : 0 ≤ (j.1 : ℤ) := Int.natCast_nonneg j.1
  exact abs_le.mpr ⟨by omega, by omega⟩

private lemma abs_wordLabel_le_aux (k : ℕ → ℕ)
    (β : ∀ i : ℕ, BGW.RandomMaps.LabelBridge (k i)) (b : ℕ) :
    |wordLabel k β b| ≤ ∑ i ∈ Finset.range b, (k i : ℤ) := by
  unfold wordLabel
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => abs_labelBridge_value_le_aux (β i) _

private lemma ae_abs_label_le_sum (k : ℕ → ℕ) (b : ℕ) :
    ∀ᵐ z ∂labelLaw k, |(z b : ℝ)| ≤ ∑ i ∈ Finset.range b, (k i : ℝ) := by
  rw [labelLaw]
  have hmeasval : Measurable (fun z : ℕ → ℤ => |(z b : ℝ)|) :=
    continuous_abs.measurable.comp
      ((Measurable.of_discrete (f := fun x : ℤ => (x : ℝ))).comp (measurable_pi_apply b))
  have hmeas : MeasurableSet {z : ℕ → ℤ |
      |(z b : ℝ)| ≤ ∑ i ∈ Finset.range b, (k i : ℝ)} :=
    measurableSet_le hmeasval measurable_const
  rw [MeasureTheory.ae_map_iff (measurable_wordLabel k).aemeasurable hmeas]
  refine Filter.Eventually.of_forall fun β => ?_
  have h := abs_wordLabel_le_aux k β b
  calc
    |(wordLabel k β b : ℝ)| = ((|wordLabel k β b| : ℤ) : ℝ) := (Int.cast_abs).symm
    _ ≤ ((∑ i ∈ Finset.range b, (k i : ℤ)) : ℝ) := by exact_mod_cast h
    _ = ∑ i ∈ Finset.range b, (k i : ℝ) := by push_cast; rfl

private lemma ae_abs_label_sub_le (k : ℕ → ℕ) (s t : ℕ) :
    ∀ᵐ z ∂labelLaw k, |(z s : ℝ) - (z t : ℝ)| ≤
      (∑ i ∈ Finset.range s, (k i : ℝ)) + ∑ i ∈ Finset.range t, (k i : ℝ) := by
  filter_upwards [ae_abs_label_le_sum k s, ae_abs_label_le_sum k t] with z hs ht
  exact (abs_sub _ _).trans (add_le_add hs ht)

private lemma wordPath_div_time (n : ℕ) (hn : 0 < n) (r : ℝ) (k : ℕ → ℕ) {s : ℕ}
    (hs : s ≤ n) :
    wordPath n r k ⟨(s : ℝ) / (n : ℝ),
      div_nonneg (Nat.cast_nonneg s) (Nat.cast_pos.mpr hn).le,
      (div_le_one (Nat.cast_pos.mpr hn)).mpr (by exact_mod_cast hs)⟩ =
      (wordWalk k s : ℝ) / r := by
  change (wordWalk k ⌊(n : ℝ) * ((s : ℝ) / (n : ℝ))⌋₊ : ℝ) / r = _
  rw [mul_div_cancel₀ _ (Nat.cast_pos.mpr hn).ne']
  simp

private lemma exists_Ico_of_monotone {τ : ℕ → ℝ} {q : ℕ} (_hτmono : Monotone τ)
    (hτ0 : τ 0 = 0) (hτq : τ q = 1) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ∃ i < q, x ∈ Set.Ico (τ i) (τ (i + 1)) := by
  have hqpos : 0 < q := by
    by_contra hq
    have hq0 : q = 0 := by omega
    rw [hq0] at hτq
    linarith
  have hex : ∃ k : ℕ, x < τ (k + 1) := by
    refine ⟨q - 1, ?_⟩
    rw [Nat.sub_add_cancel hqpos, hτq]
    exact hx1
  refine ⟨Nat.find hex, ?_, ?_⟩
  · have hle : Nat.find hex ≤ q - 1 := Nat.find_min' hex (by
      show x < τ (q - 1 + 1)
      rw [Nat.sub_add_cancel hqpos, hτq]
      exact hx1)
    omega
  · refine ⟨?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, hτ0]
      exact hx0
    · have hnot : ¬ x < τ (Nat.find hex) := by
        intro hlt
        have hprev : x < τ (Nat.find hex - 1 + 1) := by
          rw [Nat.sub_add_cancel hpos]
          exact hlt
        have hle := Nat.find_min' hex hprev
        omega
      exact le_of_not_gt hnot

private lemma exists_cover_wordLoopDist_of_oscCover
    (k : ℕ → ℕ) (n : ℕ) {r : ℝ} (hr : 0 < r) {δ : ℝ} (hδ : 0 < δ)
    {q : ℕ} (hosc : OscCover (wordPath n r k) δ q) :
    ∃ c : Fin (q + 1) → Set (Fin (n + 1)),
      (⋃ i, c i) = Set.univ ∧
      ∀ i, ∀ s ∈ c i, ∀ t ∈ c i,
        wordLoopDist k (min s.1 t.1) (max s.1 t.1) / r ≤ 4 * δ := by
  rcases hosc with ⟨τ, hτmono, hτ0, hτq, hosc_le⟩
  let c : Fin (q + 1) → Set (Fin (n + 1)) := fun i =>
    if hi : i.1 < q then
      {s : Fin (n + 1) | (s.1 : ℝ) / (n : ℝ) ∈ Set.Ico (τ i.1) (τ (i.1 + 1))}
    else
      {s : Fin (n + 1) | s.1 = n}
  refine ⟨c, ?_, ?_⟩
  · ext s
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hs : s.1 = n
    · refine ⟨⟨q, Nat.lt_succ_self q⟩, ?_⟩
      simp [c, hs]
    · have hlt : s.1 < n := by omega
      have hnpos : 0 < n := by omega
      let x : ℝ := (s.1 : ℝ) / (n : ℝ)
      have hx0 : 0 ≤ x :=
        div_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.mpr hnpos).le
      have hx1 : x < 1 := by
        have hlt' : (s.1 : ℝ) < (n : ℝ) := by exact_mod_cast hlt
        have h := (div_lt_one (Nat.cast_pos.mpr hnpos)).mpr hlt'
        simpa [x] using h
      obtain ⟨i, hiq, hmem⟩ := exists_Ico_of_monotone hτmono hτ0 hτq hx0 hx1
      have hmem' : (s.1 : ℝ) / (n : ℝ) ∈ Set.Ico (τ i) (τ (i + 1)) := by
        simpa [x] using hmem
      refine ⟨⟨i, by omega⟩, ?_⟩
      have hci : c ⟨i, by omega⟩ =
          {s : Fin (n + 1) | (s.1 : ℝ) / (n : ℝ) ∈ Set.Ico (τ i) (τ (i + 1))} := by
        simp [c, hiq]
      rw [hci]
      exact hmem'
  · intro i s hs t ht
    by_cases hn0 : n = 0
    · have hsv : s.1 = 0 := by omega
      have htv : t.1 = 0 := by omega
      rw [hsv, htv, min_self, max_self, wordLoopDist_self]
      simp [hδ.le]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn0
      have hnreal : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hnpos
      by_cases hi : i.1 < q
      · simp only [c] at hs ht
        rw [dite_eq_left hi] at hs ht
        set a : ℕ := min s.1 t.1
        set b : ℕ := max s.1 t.1
        have hab : a ≤ b := min_le_max
        have ha_mem : (a : ℝ) / (n : ℝ) ∈ Set.Ico (τ i.1) (τ (i.1 + 1)) := by
          rcases le_total s.1 t.1 with hst | hts
          · simpa [a, min_eq_left hst] using hs
          · simpa [a, min_eq_right hts] using ht
        have hb_mem : (b : ℝ) / (n : ℝ) ∈ Set.Ico (τ i.1) (τ (i.1 + 1)) := by
          rcases le_total s.1 t.1 with hst | hts
          · simpa [b, max_eq_right hst] using ht
          · simpa [b, max_eq_left hts] using hs
        have hb_le_n : b ≤ n := by
          have hslt := s.isLt
          have htlt := t.isLt
          omega
        have ha_le_n : a ≤ n := le_trans hab hb_le_n
        let timeOf : ∀ u : ℕ, u ≤ n → Set.Icc (0 : ℝ) 1 := fun u hu =>
          ⟨(u : ℝ) / (n : ℝ), div_nonneg (Nat.cast_nonneg u) hnreal.le,
            (div_le_one hnreal).mpr (by exact_mod_cast hu)⟩
        have hfloor_au : ∀ u, a ≤ u → u ≤ b →
            wordWalk k a - wordWalk k u ≤ Int.floor (2 * δ * r) := by
          intro u hau hub
          have hu_le_n : u ≤ n := le_trans hub hb_le_n
          have hu_mem : (u : ℝ) / (n : ℝ) ∈ Set.Ico (τ i.1) (τ (i.1 + 1)) := by
            refine ⟨?_, ?_⟩
            · exact le_trans ha_mem.1
                (div_le_div_of_nonneg_right (by exact_mod_cast hau) hnreal.le)
            · exact lt_of_le_of_lt
                (div_le_div_of_nonneg_right (by exact_mod_cast hub) hnreal.le) hb_mem.2
          have hosc_au := hosc_le i.1 hi (timeOf a ha_le_n) (timeOf u hu_le_n) ha_mem hu_mem
          rw [wordPath_div_time n hnpos r k ha_le_n,
            wordPath_div_time n hnpos r k hu_le_n] at hosc_au
          have hdiv : |(wordWalk k a : ℝ) / r - (wordWalk k u : ℝ) / r| =
              |(wordWalk k a : ℝ) - (wordWalk k u : ℝ)| / r := by
            rw [← sub_div, abs_div, abs_of_pos hr]
          rw [hdiv, div_le_iff₀ hr] at hosc_au
          have hreal : ((wordWalk k a - wordWalk k u : ℤ) : ℝ) ≤ 2 * δ * r := by
            rw [Int.cast_sub]
            exact (le_abs_self _).trans hosc_au
          exact (Int.le_floor).2 hreal
        have hfloor_bu : ∀ u, a ≤ u → u ≤ b →
            wordWalk k b - wordWalk k u ≤ Int.floor (2 * δ * r) := by
          intro u hau hub
          have hu_le_n : u ≤ n := le_trans hub hb_le_n
          have hu_mem : (u : ℝ) / (n : ℝ) ∈ Set.Ico (τ i.1) (τ (i.1 + 1)) := by
            refine ⟨?_, ?_⟩
            · exact le_trans ha_mem.1
                (div_le_div_of_nonneg_right (by exact_mod_cast hau) hnreal.le)
            · exact lt_of_le_of_lt
                (div_le_div_of_nonneg_right (by exact_mod_cast hub) hnreal.le) hb_mem.2
          have hosc_bu := hosc_le i.1 hi (timeOf b hb_le_n) (timeOf u hu_le_n) hb_mem hu_mem
          rw [wordPath_div_time n hnpos r k hb_le_n,
            wordPath_div_time n hnpos r k hu_le_n] at hosc_bu
          have hdiv : |(wordWalk k b : ℝ) / r - (wordWalk k u : ℝ) / r| =
              |(wordWalk k b : ℝ) - (wordWalk k u : ℝ)| / r := by
            rw [← sub_div, abs_div, abs_of_pos hr]
          rw [hdiv, div_le_iff₀ hr] at hosc_bu
          have hreal : ((wordWalk k b - wordWalk k u : ℤ) : ℝ) ≤ 2 * δ * r := by
            rw [Int.cast_sub]
            exact (le_abs_self _).trans hosc_bu
          exact (Int.le_floor).2 hreal
        have hdist := wordLoopDist_le_of_osc k hab (h := Int.floor (2 * δ * r))
          (fun u hau hub => ⟨hfloor_au u hau hub, hfloor_bu u hau hub⟩)
        have hfloor_le : (Int.floor (2 * δ * r) : ℝ) ≤ 2 * δ * r := Int.floor_le _
        have hfinal : wordLoopDist k a b / r ≤ 4 * δ := by
          rw [div_le_iff₀ hr]
          have hbound : wordLoopDist k a b ≤ 4 * δ * r := by
            calc
              wordLoopDist k a b ≤ 2 * (Int.floor (2 * δ * r) : ℝ) := hdist
              _ ≤ 2 * (2 * δ * r) := by linarith
              _ = 4 * δ * r := by ring
          linarith
        simpa [a, b] using hfinal
      · have hsval : s.1 = n := by
          simp only [c] at hs
          rw [dite_eq_right hi] at hs
          exact hs
        have htval : t.1 = n := by
          simp only [c] at ht
          rw [dite_eq_right hi] at ht
          exact ht
        rw [hsval, htval, min_self, max_self, wordLoopDist_self]
        simp [hδ.le]

private lemma sqrt_mul_two_pow_24 {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt x ^ 24 = x ^ 12 := by
  rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, Real.sq_sqrt hx]

private lemma abs_pow_24_eq_pow (x : ℝ) : |x| ^ 24 = x ^ 24 := by
  have hnonneg : 0 ≤ x ^ 24 := by
    rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul]
    exact pow_nonneg (sq_nonneg x) 12
  rw [← abs_pow, abs_of_nonneg hnonneg]

private lemma exists_mul_pow_two_neg_quarter_le {K c : ℝ} (_hK : 0 < K) (hc : 0 < c) :
    ∃ k : ℕ, K * (2 : ℝ) ^ (-(k : ℝ) / 4) ≤ c := by
  have h0 : 0 ≤ (2 : ℝ) ^ (-(1 : ℝ) / 4) :=
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
  have h1 : (2 : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have htend : Tendsto (fun k : ℕ => ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1
  have hlim : Tendsto (fun k : ℕ => K * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K)).mul htend
  have hev : ∀ᶠ k : ℕ in atTop, K * ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k < c :=
    hlim.eventually (Iio_mem_nhds hc)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, ?_⟩
  have hlt := hN N le_rfl
  have hpow_eq : ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ N = (2 : ℝ) ^ (-(N : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [hpow_eq] at hlt
  exact le_of_lt hlt

private lemma lintegral_labelLaw_Z_sub_pow_le
    (k : ℕ → ℕ) (n : ℕ) {r : ℝ} (hr : 0 < r) {C : ℝ}
    (hC : ∀ {s t : ℕ}, s ≤ t →
      ∫ z, ((z t : ℝ) - (z s : ℝ)) ^ (2 * 12) ∂labelLaw k ≤
        C * wordLoopDist k s t ^ 12)
    (s t : Fin (n + 1)) :
    ∫⁻ z, ENNReal.ofReal
        (|((z s.1 : ℝ) / Real.sqrt (2 * r)) - ((z t.1 : ℝ) / Real.sqrt (2 * r))| ^ 24)
        ∂labelLaw k ≤
      ENNReal.ofReal ((C / 2 ^ 12) *
        (wordLoopDist k (min s.1 t.1) (max s.1 t.1) / r) ^ 12) := by
  let sq : ℝ := Real.sqrt (2 * r)
  have hsqpos : 0 < sq := by
    dsimp [sq]
    exact Real.sqrt_pos.mpr (by positivity)
  let Z : Fin (n + 1) → (ℕ → ℤ) → ℝ := fun i z => (z i.1 : ℝ) / sq
  let F : (ℕ → ℤ) → ℝ := fun z => |Z s z - Z t z| ^ 24
  have hZmeas : ∀ i : Fin (n + 1), Measurable (fun z : ℕ → ℤ => (z i.1 : ℝ)) := by
    intro i
    exact (Measurable.of_discrete (f := fun x : ℤ => (x : ℝ))).comp
      (measurable_pi_apply i.1)
  have hFmeas : Measurable F := by
    dsimp [F, Z]
    have hsub : Measurable (fun z : ℕ → ℤ =>
        (z s.1 : ℝ) / sq - (z t.1 : ℝ) / sq) :=
      ((hZmeas s).div_const sq).sub ((hZmeas t).div_const sq)
    exact (continuous_abs.measurable.comp hsub).pow_const 24
  let Ds : ℝ := ∑ i ∈ Finset.range s.1, (k i : ℝ)
  let Dt : ℝ := ∑ i ∈ Finset.range t.1, (k i : ℝ)
  have hbound_ae : ∀ᵐ z ∂labelLaw k, |Z s z - Z t z| ≤ (Ds + Dt) / sq := by
    filter_upwards [ae_abs_label_sub_le k s.1 t.1] with z hz
    dsimp [Z, Ds, Dt] at *
    rw [← sub_div, abs_div, abs_of_pos hsqpos]
    exact div_le_div_of_nonneg_right hz hsqpos.le
  let M : ℝ := ((Ds + Dt) / sq) ^ 24
  have hFint : Integrable F (labelLaw k) := by
    refine Integrable.of_bound hFmeas.aestronglyMeasurable M ?_
    filter_upwards [hbound_ae] with z hz
    dsimp [F, M]
    rw [abs_of_nonneg (pow_nonneg (abs_nonneg _) 24)]
    exact pow_le_pow_left₀ (abs_nonneg _) hz 24
  have hinlin := ofReal_integral_eq_lintegral_ofReal hFint
    (Eventually.of_forall fun z => by dsimp [F]; positivity)
  rw [← hinlin]
  apply ENNReal.ofReal_le_ofReal
  have hfun_eq : F = fun z : ℕ → ℤ =>
      |(z s.1 : ℝ) - (z t.1 : ℝ)| ^ 24 / (2 * r) ^ 12 := by
    funext z
    dsimp [F, Z, sq]
    rw [← sub_div, abs_div, abs_of_pos hsqpos, div_pow]
    congr 1
    exact sqrt_mul_two_pow_24 (by positivity)
  have hdiv_const : ∫ z : ℕ → ℤ, |(z s.1 : ℝ) - (z t.1 : ℝ)| ^ 24 / (2 * r) ^ 12 ∂labelLaw k =
      (∫ z : ℕ → ℤ, |(z s.1 : ℝ) - (z t.1 : ℝ)| ^ 24 ∂labelLaw k) / (2 * r) ^ 12 := by
    rw [integral_div]
  let a : ℕ := min s.1 t.1
  let b : ℕ := max s.1 t.1
  have hab : a ≤ b := min_le_max
  have hfun_eq_abs : (fun z : ℕ → ℤ => |(z s.1 : ℝ) - (z t.1 : ℝ)| ^ 24) =
      fun z : ℕ → ℤ => ((z b : ℝ) - (z a : ℝ)) ^ 24 := by
    funext z
    rcases le_total s.1 t.1 with hst | hts
    · have ha : a = s.1 := min_eq_left hst
      have hb : b = t.1 := max_eq_right hst
      rw [ha, hb]
      rw [abs_sub_comm, abs_pow_24_eq_pow]
    · have ha : a = t.1 := min_eq_right hts
      have hb : b = s.1 := max_eq_left hts
      rw [ha, hb]
      rw [abs_pow_24_eq_pow]
  have hC_a_b := hC (s := a) (t := b) hab
  calc
    ∫ z, F z ∂labelLaw k
      = ∫ z, (|(z s.1 : ℝ) - (z t.1 : ℝ)| ^ 24 / (2 * r) ^ 12) ∂labelLaw k := by
        rw [hfun_eq]
    _ = (∫ z, |(z s.1 : ℝ) - (z t.1 : ℝ)| ^ 24 ∂labelLaw k) / (2 * r) ^ 12 := by
        exact hdiv_const
    _ = (∫ z, ((z b : ℝ) - (z a : ℝ)) ^ 24 ∂labelLaw k) / (2 * r) ^ 12 := by
        rw [hfun_eq_abs]
    _ ≤ (C * wordLoopDist k a b ^ 12) / (2 * r) ^ 12 :=
        div_le_div_of_nonneg_right hC_a_b (by positivity)
    _ = (C / 2 ^ 12) * (wordLoopDist k (min s.1 t.1) (max s.1 t.1) / r) ^ 12 := by
        rw [show (2 * r) ^ 12 = (2 : ℝ) ^ 12 * r ^ 12 by rw [mul_pow]]
        rw [div_pow]
        dsimp [a, b]
        field_simp [hr.ne']

/-- If the rescaled paths of random words, arranged uniformly and read from an arbitrary position, converge in
law, then the labels divided by the square root of the scale have a uniform modulus of continuity, with
probability close to one. -/
theorem exists_eventually_measure_label_sub_le (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop atTop)
    (hsum : ∀ j, ∀ᵐ x ∂ν j, ∑ i, x i + 1 = N j)
    (hbdd : ∀ η > 0, ∃ A : ℝ, ∀ᶠ j in atTop,
      arrangedLaw (ν j) {ω | ∃ u : I, A < |arrangedPath (r j) ω u|} ≤ ENNReal.ofReal η)
    (m : ∀ j, (Fin (N j) → ℕ) → Equiv.Perm (Fin (N j)) → ℕ) {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    (hpath : TendstoInDistribution (fun j ω => wordPath (N j) (r j) (rotatedWord (m j) ω)) atTop
      (fun f => f) (fun j => arrangedLaw (ν j)) Q)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ᶠ j in atTop, labelledWordLaw (ν j) (m j)
      {w | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * N j ∧
        ε * √(2 * r j) < |(w.2 s : ℝ) - w.2 t|} ≤ ENNReal.ofReal η := by
  classical
  have hη4 : 0 < η / 4 := by positivity
  obtain ⟨C, hCpos, hC⟩ := exists_integral_labelLaw_sub_pow_le 12
  obtain ⟨A0, hA0⟩ := exists_eventually_measure_not_oscCover_le (N := N) (r := r) hr hsum hbdd m hη4
  obtain ⟨K, hKpos, hK⟩ :=
    exists_lintegral_iSup_increment_le_of_moment (A0 + 1) 4 (C / 2 ^ 12)
  have hεη : 0 < ε * η / 4 := by positivity
  obtain ⟨k0, hk0⟩ := exists_mul_pow_two_neg_quarter_le hKpos hεη
  obtain ⟨δ, hδpos, hδ⟩ := exists_eventually_measure_wordLoopDist_le (N := N) (r := r) hN hr
    (k := fun j ω => rotatedWord (m j) ω) (Q := Q) hpath
    (ε := (2 : ℝ)⁻¹ ^ k0) (by positivity) (η := η / 4) hη4
  refine ⟨δ, hδpos, ?_⟩
  filter_upwards [hA0, hδ, hN.eventually (eventually_gt_atTop 0),
    hr.eventually (eventually_gt_atTop 0)] with j hA0j hδj hNjpos hrjpos
  let kword : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) → ℕ → ℕ :=
    fun ω => rotatedWord (m j) ω
  let coverBad : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
    {ω | ¬ ∀ k : ℕ, ∃ q : ℕ, (q : ℝ) ≤ A0 * 8 ^ k ∧
      OscCover (wordPath (N j) (r j) (kword ω)) ((2 : ℝ)⁻¹ ^ k) q}
  let timeBad : Set ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) :=
    {ω | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * N j ∧
      (2 : ℝ)⁻¹ ^ k0 * r j < wordLoopDist (kword ω) s t}
  have hcoverBad_le : arrangedLaw (ν j) coverBad ≤ ENNReal.ofReal (η / 4) := by
    simpa [coverBad, kword] using hA0j
  have htimeBad_le : arrangedLaw (ν j) timeBad ≤ ENNReal.ofReal (η / 4) := by
    simpa [timeBad, kword] using hδj
  have hCTmeas : MeasurableSet (coverBad ∪ timeBad) :=
    (Set.countable_univ.mono (Set.subset_univ _)).measurableSet
  let E : Set (((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ)) :=
    {w | ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * N j ∧
      ε * √(2 * r j) < |(w.2 s : ℝ) - w.2 t|}
  have hEmeas : MeasurableSet E := by
    have hval : ∀ s : ℕ, Measurable
        (fun w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ) =>
          (w.2 s : ℝ)) := by
      intro s
      exact (Measurable.of_discrete (f := fun x : ℤ => (x : ℝ))).comp
        ((measurable_pi_apply s).comp measurable_snd)
    let P : ℕ → ℕ → Prop := fun s t =>
      s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - (s : ℝ) ≤ δ * N j
    have hset_eq : E = ⋃ s : ℕ, ⋃ t : ℕ,
        if P s t then
          {w : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) × (ℕ → ℤ) |
            ε * √(2 * r j) < |(w.2 s : ℝ) - (w.2 t : ℝ)|}
        else ∅ := by
      ext w
      simp only [E, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨s, t, hst, ht, hclose, hlarge⟩
        refine ⟨s, t, ?_⟩
        rw [ite_eq_left ⟨hst, ht, hclose⟩]
        exact hlarge
      · rintro ⟨s, t, hmem⟩
        by_cases hp : P s t
        · rw [ite_eq_left hp] at hmem
          exact ⟨s, t, hp.1, hp.2.1, hp.2.2, hmem⟩
        · rw [ite_eq_right hp] at hmem
          exact hmem.elim
    rw [hset_eq]
    refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun t => ?_
    by_cases hp : P s t
    · rw [ite_eq_left hp]
      exact measurableSet_lt measurable_const
        (continuous_abs.measurable.comp ((hval s).sub (hval t)))
    · rw [ite_eq_right hp]
      exact MeasurableSet.empty
  have hpoint : ∀ ω : (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)),
      labelKernel (m j) ω (Prod.mk ω ⁻¹' E) ≤
        (coverBad ∪ timeBad).indicator (1 : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) → ENNReal) ω +
          ENNReal.ofReal (η / 4) := by
    intro ω
    by_cases hω : ω ∈ coverBad ∪ timeBad
    · rw [Set.indicator_of_mem hω]
      have hmuniv : labelKernel (m j) ω Set.univ = 1 :=
        ((inferInstance : IsMarkovKernel (labelKernel (m j))).isProbabilityMeasure ω).measure_univ
      have hle1 : labelKernel (m j) ω (Prod.mk ω ⁻¹' E) ≤ 1 := by
        have hmono : labelKernel (m j) ω (Prod.mk ω ⁻¹' E) ≤
            labelKernel (m j) ω Set.univ :=
          measure_mono (Set.subset_univ _)
        simpa [hmuniv] using hmono
      exact le_trans hle1 (le_add_right le_rfl)
    · rw [Set.indicator_of_notMem hω, zero_add]
      have hcoverGood : ∀ k : ℕ, ∃ q : ℕ, (q : ℝ) ≤ A0 * 8 ^ k ∧
          OscCover (wordPath (N j) (r j) (kword ω)) ((2 : ℝ)⁻¹ ^ k) q := by
        by_contra h
        apply hω
        refine Or.inl ?_
        simpa [coverBad, kword] using h
      have htimeGood : ¬ ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * N j ∧
          (2 : ℝ)⁻¹ ^ k0 * r j < wordLoopDist (kword ω) s t := by
        intro h
        apply hω
        refine Or.inr ?_
        simpa [timeBad, kword] using h
      let k' : ℕ → ℕ := kword ω
      let S : Type := Fin (N j + 1)
      let rho : S → S → ℝ := fun s t =>
        wordLoopDist k' (min s.1 t.1) (max s.1 t.1) / r j
      let Z : S → (ℕ → ℤ) → ℝ := fun s z => (z s.1 : ℝ) / Real.sqrt (2 * r j)
      have hcov : ∀ kc : ℕ, ∃ m : ℕ, (m : ℝ) ≤ (A0 + 1) * 8 ^ kc ∧
          ∃ c : Fin m → Set S, (⋃ i, c i) = Set.univ ∧
            ∀ i, ∀ s ∈ c i, ∀ t ∈ c i, rho s t ≤ 4 * (2 : ℝ)⁻¹ ^ kc := by
        intro kc
        obtain ⟨q, hq, hosc⟩ := hcoverGood kc
        have hδpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ kc := by positivity
        obtain ⟨c, hcuniv, hcdiam⟩ :=
          exists_cover_wordLoopDist_of_oscCover k' (N j) hrjpos hδpos hosc
        refine ⟨q + 1, ?_, c, hcuniv, ?_⟩
        · have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ kc := one_le_pow₀ (by norm_num)
          have hA : (A0 + 1) * (8 : ℝ) ^ kc = A0 * (8 : ℝ) ^ kc + (8 : ℝ) ^ kc := by ring
          rw [hA]
          have hq' : (q : ℝ) + 1 ≤ A0 * (8 : ℝ) ^ kc + (8 : ℝ) ^ kc := by
            nlinarith
          push_cast
          exact hq'
        · intro i s hs t ht
          simpa [rho, k'] using hcdiam i s hs t ht
      have hρ0 : ∀ s, rho s s = 0 := by
        intro s
        dsimp [rho]
        rw [min_self, max_self, wordLoopDist_self, zero_div]
      have hρsym : ∀ s t, rho s t = rho t s := by
        intro s t
        dsimp [rho]
        rw [min_comm, max_comm]
      have hρtri : ∀ s t w, rho s w ≤ rho s t + rho t w := by
        intro s t w
        dsimp [rho]
        rw [← add_div]
        exact div_le_div_of_nonneg_right (wordLoopDist_triangle k' s.1 t.1 w.1) hrjpos.le
      have hZmeas : ∀ s : S, Measurable (Z s) := by
        intro s
        dsimp [Z]
        exact ((Measurable.of_discrete (f := fun x : ℤ => (x : ℝ))).comp
          (measurable_pi_apply s.1)).div_const _
      have hMom : ∀ s t : S,
          ∫⁻ z, ENNReal.ofReal (|Z s z - Z t z| ^ 24) ∂labelLaw k' ≤
            ENNReal.ofReal ((C / 2 ^ 12) * rho s t ^ 12) := by
        intro s t
        simpa [Z, rho] using lintegral_labelLaw_Z_sub_pow_le k' (N j) hrjpos (hC k') s t
      have hsup_bound := hK (S := S) rho hρ0 hρsym hρtri hcov
        (labelLaw k') Z hZmeas hMom k0
      let W : (ℕ → ℤ) → ENNReal := fun z =>
        ⨆ (s : S) (t : S) (_ : rho s t ≤ (2 : ℝ)⁻¹ ^ k0),
          ENNReal.ofReal |Z s z - Z t z|
      let Ch : Set (ℕ → ℤ) :=
        {z | ∃ s t : S, rho s t ≤ (2 : ℝ)⁻¹ ^ k0 ∧ ε < |Z s z - Z t z|}
      have hWmeas : Measurable W := by
        refine Measurable.iSup (fun s : S => ?_)
        refine Measurable.iSup (fun t : S => ?_)
        exact Measurable.iSup_Prop (rho s t ≤ (2 : ℝ)⁻¹ ^ k0)
          (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp ((hZmeas s).sub (hZmeas t))))
      have hCh_le : labelLaw k' Ch ≤ ENNReal.ofReal (η / 4) := by
        have hsub : Ch ⊆ {z : ℕ → ℤ | ENNReal.ofReal ε ≤ W z} := by
          rintro z ⟨s, t, hρ, hlt⟩
          refine le_trans ?_ (le_iSup (fun s' : S =>
            ⨆ (t' : S) (_ : rho s' t' ≤ (2 : ℝ)⁻¹ ^ k0),
              ENNReal.ofReal |Z s' z - Z t' z|) s)
          refine le_trans ?_ (le_iSup (fun t' : S =>
            ⨆ (_ : rho s t' ≤ (2 : ℝ)⁻¹ ^ k0),
              ENNReal.ofReal |Z s z - Z t' z|) t)
          exact le_trans (ENNReal.ofReal_le_ofReal hlt.le)
            (le_iSup (fun _ : rho s t ≤ (2 : ℝ)⁻¹ ^ k0 =>
              ENNReal.ofReal |Z s z - Z t z|) hρ)
        calc labelLaw k' Ch
          ≤ labelLaw k' {z : ℕ → ℤ | ENNReal.ofReal ε ≤ W z} := measure_mono hsub
          _ ≤ (∫⁻ z, W z ∂labelLaw k') / ENNReal.ofReal ε :=
              meas_ge_le_lintegral_div hWmeas.aemeasurable
                (ENNReal.ofReal_ne_zero_iff.mpr hε) ENNReal.ofReal_ne_top
          _ ≤ ENNReal.ofReal (K * (2 : ℝ) ^ (-(k0 : ℝ) / 4)) / ENNReal.ofReal ε :=
              ENNReal.div_le_div_right hsup_bound _
          _ = ENNReal.ofReal ((K * (2 : ℝ) ^ (-(k0 : ℝ) / 4)) / ε) := by
              rw [ENNReal.ofReal_div_of_pos hε]
          _ ≤ ENNReal.ofReal (η / 4) := by
              apply ENNReal.ofReal_le_ofReal
              rw [div_le_iff₀ hε]
              nlinarith [hk0]
      have hsec : (Prod.mk ω ⁻¹' E) ⊆ Ch := by
        intro z hz
        have hz' : ∃ s t : ℕ, s ≤ t ∧ t ≤ N j ∧ (t : ℝ) - s ≤ δ * N j ∧
            ε * √(2 * r j) < |(z s : ℝ) - z t| := by
          simpa [E] using hz
        obtain ⟨s0, t0, hst0, ht0, hclose, hlarge⟩ := hz'
        let s : S := ⟨s0, by omega⟩
        let t : S := ⟨t0, by omega⟩
        have hsle : s.1 ≤ t.1 := hst0
        have hmin : min s.1 t.1 = s.1 := min_eq_left hsle
        have hmax : max s.1 t.1 = t.1 := max_eq_right hsle
        have hρ : rho s t ≤ (2 : ℝ)⁻¹ ^ k0 := by
          dsimp [rho]
          rw [hmin, hmax]
          have hnot : ¬ (2 : ℝ)⁻¹ ^ k0 * r j < wordLoopDist k' s.1 t.1 := by
            intro hbad
            exact htimeGood ⟨s.1, t.1, hsle, ht0, hclose, hbad⟩
          have hle : wordLoopDist k' s.1 t.1 ≤ (2 : ℝ)⁻¹ ^ k0 * r j := le_of_not_gt hnot
          rw [div_le_iff₀ hrjpos]
          exact hle
        have hεZ : ε < |Z s z - Z t z| := by
          have hsqrtpos : 0 < Real.sqrt (2 * r j) := Real.sqrt_pos.mpr (by positivity)
          dsimp [Z]
          rw [← sub_div, abs_div, abs_of_pos hsqrtpos]
          rw [lt_div_iff₀ hsqrtpos]
          exact hlarge
        exact ⟨s, t, hρ, hεZ⟩
      have hκeq : labelKernel (m j) ω = labelLaw k' := rfl
      rw [hκeq]
      exact (measure_mono hsec).trans hCh_le
  have hcomp : labelledWordLaw (ν j) (m j) E =
      ∫⁻ ω, labelKernel (m j) ω (Prod.mk ω ⁻¹' E) ∂arrangedLaw (ν j) := by
    rw [labelledWordLaw]
    exact Measure.compProd_apply hEmeas
  calc labelledWordLaw (ν j) (m j) E
      = ∫⁻ ω, labelKernel (m j) ω (Prod.mk ω ⁻¹' E) ∂arrangedLaw (ν j) := hcomp
    _ ≤ ∫⁻ ω, ((coverBad ∪ timeBad).indicator
          (1 : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) → ENNReal) ω +
            ENNReal.ofReal (η / 4)) ∂arrangedLaw (ν j) := lintegral_mono hpoint
    _ = (∫⁻ ω, (coverBad ∪ timeBad).indicator
            (1 : ((Fin (N j) → ℕ) × Equiv.Perm (Fin (N j))) → ENNReal) ω
            ∂arrangedLaw (ν j)) +
          ∫⁻ ω, ENNReal.ofReal (η / 4) ∂arrangedLaw (ν j) := by
        rw [lintegral_add_left]
        exact (measurable_const : Measurable fun _ :
          (Fin (N j) → ℕ) × Equiv.Perm (Fin (N j)) => (1 : ENNReal)).indicator hCTmeas
    _ = arrangedLaw (ν j) (coverBad ∪ timeBad) +
          ENNReal.ofReal (η / 4) := by
        rw [lintegral_indicator_one hCTmeas, lintegral_const]
        simp
    _ ≤ ENNReal.ofReal η := by
        have h_union : arrangedLaw (ν j) (coverBad ∪ timeBad) ≤
            ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) :=
          (measure_union_le coverBad timeBad).trans (add_le_add hcoverBad_le htimeBad_le)
        have hsum : ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) + ENNReal.ofReal (η / 4) ≤
            ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          linarith
        exact (add_le_add h_union (le_refl (ENNReal.ofReal (η / 4)))).trans hsum


end LevyMaps
