module

public import BGW.Skorokhod.PolishTightness
public import BGW.Skorokhod.ShiftIncrement
public import BGW.Skorokhod.Restrict
public import Mathlib.Order.Filter.ENNReal

/-!
# Tightness of a family of paths cut at a fixed time
-/

@[expose] public section

namespace LevyMaps

open Set MeasureTheory Filter BGW.Skorokhod
open scoped Topology ENNReal

/-- The value of the increment path after `a` at a time `s ≥ a`. -/
private lemma shiftIncrement_apply_eq {T a : ℝ} (ha0 : 0 ≤ a) (haT : a ≤ T) (f : D T ℝ)
    (s : Icc (0 : ℝ) T) (hs : a ≤ (s : ℝ)) :
    shiftIncrement ha0 haT f ⟨(s : ℝ) - a, by linarith [s.2.1], by linarith [s.2.2]⟩ =
      f s - f ⟨a, ha0, haT⟩ := by
  simp only [shiftIncrement, coe_mk]
  rw [show (⟨a + ((s : ℝ) - a), by linarith [s.2.1], by linarith [s.2.2]⟩ : Icc (0 : ℝ) T) = s
    from Subtype.ext (by ring)]

/-- The càdlàg modulus after time `a` is bounded by the moduli of the restriction and of the
increment path. -/
private theorem cadlagModulus_le_of_restrict_shiftIncrement {T a : ℝ} (ha0 : 0 < a)
    (haT : a < T) (f : D T ℝ) {δ₁ δ₂ ε : ℝ} (hδ₁ : 0 < δ₁) (hδ₁a : δ₁ < a)
    (hδ₂ : 0 < δ₂) (hδ₂T : δ₂ < T - a)
    (h₁ : cadlagModulus (restrict haT.le f) δ₁ ≤ ε)
    (h₂ : cadlagModulus (shiftIncrement ha0.le haT.le f) δ₂ ≤ ε) :
    cadlagModulus f (min δ₁ δ₂) ≤ ε := by
  apply le_of_forall_pos_le_add
  intro η hη
  have hε0 : 0 ≤ ε := (cadlagModulus_nonneg (restrict haT.le f) δ₁).trans h₁
  have hεη : 0 < ε + η := by linarith
  have h₁lt : cadlagModulus (restrict haT.le f) δ₁ < ε + η := by linarith
  have h₂lt : cadlagModulus (shiftIncrement ha0.le haT.le f) δ₂ < ε + η := by linarith
  obtain ⟨r₁, p, hp0, hpa, hpmono, hpstep, hposc⟩ :=
    exists_partition_of_cadlagModulus_lt (restrict haT.le f) hδ₁ hδ₁a h₁lt
  obtain ⟨r₂, q, hq0, hqT, hqmono, hqstep, hqosc⟩ :=
    exists_partition_of_cadlagModulus_lt (shiftIncrement ha0.le haT.le f) hδ₂ hδ₂T h₂lt
  have hr₁ : 0 < r₁ := by
    by_contra h
    have hr : r₁ = 0 := by omega
    subst hr
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast, hp0] at hpa
    linarith
  have hr₂ : 0 < r₂ := by
    by_contra h
    have hr : r₂ = 0 := by omega
    subst hr
    have hlast : (Fin.last 0 : Fin 1) = 0 := rfl
    rw [hlast, hq0] at hqT
    linarith
  let t : Fin (r₁ + r₂ + 1) → ℝ := fun i =>
    if h : (i : ℕ) ≤ r₁ then p ⟨(i : ℕ), by omega⟩
    else a + q ⟨(i : ℕ) - r₁, by have := i.isLt; omega⟩
  have ht_left : ∀ (i : Fin (r₁ + r₂ + 1)) (h : (i : ℕ) ≤ r₁),
      t i = p ⟨(i : ℕ), by omega⟩ := fun i h => dite_eq_left h
  have ht_right : ∀ (i : Fin (r₁ + r₂ + 1)) (h : ¬ (i : ℕ) ≤ r₁),
      t i = a + q ⟨(i : ℕ) - r₁, by have := i.isLt; omega⟩ := fun i h => dite_eq_right h
  have ht0 : t 0 = 0 := by
    rw [ht_left 0 (Nat.zero_le _)]
    exact hp0
  have htlast : t (Fin.last (r₁ + r₂)) = T := by
    have hgt : ¬ ((Fin.last (r₁ + r₂) : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
      simp only [Fin.val_last]
      omega
    rw [ht_right _ hgt]
    have hidx : (⟨((Fin.last (r₁ + r₂) : Fin (r₁ + r₂ + 1)) : ℕ) - r₁,
        by have := (Fin.last (r₁ + r₂) : Fin (r₁ + r₂ + 1)).isLt; omega⟩ : Fin (r₂ + 1)) =
        Fin.last r₂ := by
      ext
      simp only [Fin.val_last]
      omega
    rw [hidx, hqT]
    ring
  have htmono : StrictMono t := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    by_cases h : (i : ℕ) < r₁
    · have h1 : ((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
        simp only [Fin.val_castSucc]; omega
      have h2 : ((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
        simp only [Fin.val_succ]; omega
      rw [ht_left _ h1, ht_left _ h2]
      have hlt : (⟨((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ : Fin (r₁ + 1)) <
          (⟨((i.succ : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ : Fin (r₁ + 1)) := by
        simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
        omega
      exact hpmono hlt
    · by_cases hEq : (i : ℕ) = r₁
      · have h1 : ((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_castSucc]; omega
        have h2 : ¬ ((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_succ]; omega
        rw [ht_left _ h1, ht_right _ h2]
        have hpc : p ⟨((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ = a := by
          have hidx : (⟨((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ : Fin (r₁ + 1)) =
              Fin.last r₁ := by
            ext
            simp only [Fin.val_castSucc, Fin.val_last]
            omega
          rw [hidx, hpa]
        rw [hpc]
        have hq0lt : (0 : Fin (r₂ + 1)) <
            (⟨((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) - r₁, by omega⟩ : Fin (r₂ + 1)) := by
          simp only [Fin.lt_def, Fin.val_zero, Fin.val_succ]
          omega
        have := hqmono hq0lt
        rw [hq0] at this
        linarith
      · have h1 : ¬ ((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_castSucc]; omega
        have h2 : ¬ ((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_succ]; omega
        rw [ht_right _ h1, ht_right _ h2]
        have hlt : (⟨((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ) - r₁, by omega⟩ : Fin (r₂ + 1)) <
            (⟨((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) - r₁, by omega⟩ : Fin (r₂ + 1)) := by
          simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          omega
        have := hqmono hlt
        linarith
  have htstep : ∀ i : Fin (r₁ + r₂), min δ₁ δ₂ < t i.succ - t i.castSucc := by
    intro i
    by_cases h : (i : ℕ) < r₁
    · have h1 : ((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
        simp only [Fin.val_castSucc]; omega
      have h2 : ((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
        simp only [Fin.val_succ]; omega
      rw [ht_left _ h1, ht_left _ h2]
      have hstep := hpstep ⟨(i : ℕ), h⟩
      have hA : (⟨((i.succ : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ : Fin (r₁ + 1)) =
          Fin.succ (⟨(i : ℕ), h⟩ : Fin r₁) := by
        ext
        simp only [Fin.val_succ]
      have hB : (⟨((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ : Fin (r₁ + 1)) =
          Fin.castSucc (⟨(i : ℕ), h⟩ : Fin r₁) := by
        ext
        simp only [Fin.val_castSucc]
      rw [hA, hB]
      exact (min_le_left δ₁ δ₂).trans_lt hstep
    · by_cases hEq : (i : ℕ) = r₁
      · have h1 : ((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_castSucc]; omega
        have h2 : ¬ ((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_succ]; omega
        rw [ht_left _ h1, ht_right _ h2]
        have hp_last : p ⟨((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ = a := by
          have hidx : (⟨((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ : Fin (r₁ + 1)) =
              Fin.last r₁ := by
            ext
            simp only [Fin.val_castSucc, Fin.val_last]
            omega
          rw [hidx, hpa]
        have hq_idx : (⟨((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) - r₁, by omega⟩ : Fin (r₂ + 1)) =
            Fin.succ (⟨0, hr₂⟩ : Fin r₂) := by
          ext
          simp only [Fin.val_succ]
          omega
        rw [hp_last, hq_idx]
        have hstep := hqstep ⟨0, hr₂⟩
        have hq_cast : q (Fin.castSucc (⟨0, hr₂⟩ : Fin r₂)) = 0 := hq0
        rw [hq_cast, sub_zero] at hstep
        have hrew : a + q (Fin.succ (⟨0, hr₂⟩ : Fin r₂)) - a =
            q (Fin.succ (⟨0, hr₂⟩ : Fin r₂)) := by ring
        rw [hrew]
        exact (min_le_right δ₁ δ₂).trans_lt hstep
      · have h1 : ¬ ((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_castSucc]; omega
        have h2 : ¬ ((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_succ]; omega
        rw [ht_right _ h1, ht_right _ h2]
        have hk_succ : (⟨((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) - r₁, by omega⟩ : Fin (r₂ + 1)) =
            Fin.succ (⟨(i : ℕ) - r₁, by omega⟩ : Fin r₂) := by
          ext
          simp only [Fin.val_succ]
          omega
        have hk_cast : (⟨((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ) - r₁, by omega⟩ : Fin (r₂ + 1)) =
            Fin.castSucc (⟨(i : ℕ) - r₁, by omega⟩ : Fin r₂) := by
          ext
          simp only [Fin.val_castSucc]
        rw [hk_succ, hk_cast]
        have hstep := hqstep ⟨(i : ℕ) - r₁, by omega⟩
        have hrew : a + q (Fin.succ (⟨(i : ℕ) - r₁, by omega⟩ : Fin r₂)) -
            (a + q (Fin.castSucc (⟨(i : ℕ) - r₁, by omega⟩ : Fin r₂))) =
            q (Fin.succ (⟨(i : ℕ) - r₁, by omega⟩ : Fin r₂)) -
            q (Fin.castSucc (⟨(i : ℕ) - r₁, by omega⟩ : Fin r₂)) := by ring
        rw [hrew]
        exact (min_le_right δ₁ δ₂).trans_lt hstep
  have htosc : ∀ (i : Fin (r₁ + r₂)) (s u : Icc (0 : ℝ) T),
      t i.castSucc ≤ s → (s : ℝ) < t i.succ →
      t i.castSucc ≤ u → (u : ℝ) < t i.succ → dist (f s) (f u) ≤ ε + η := by
    intro i s u hs hs' hu hu'
    by_cases h : (i : ℕ) < r₁
    · have h1 : ((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
        simp only [Fin.val_castSucc]; omega
      have h2 : ((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
        simp only [Fin.val_succ]; omega
      have htc : t i.castSucc = p ⟨((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ :=
        ht_left _ h1
      have hts : t i.succ = p ⟨((i.succ : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ :=
        ht_left _ h2
      have hp_cast : (⟨((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ : Fin (r₁ + 1)) =
          Fin.castSucc (⟨(i : ℕ), h⟩ : Fin r₁) := by
        ext
        simp only [Fin.val_castSucc]
      have hp_succ : (⟨((i.succ : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ : Fin (r₁ + 1)) =
          Fin.succ (⟨(i : ℕ), h⟩ : Fin r₁) := by
        ext
        simp only [Fin.val_succ]
      have hle : t i.succ ≤ a := by
        rw [hts, hp_succ]
        have hle' : Fin.succ (⟨(i : ℕ), h⟩ : Fin r₁) ≤ Fin.last r₁ := by
          simp only [Fin.le_def, Fin.val_succ, Fin.val_last]
          omega
        simpa only [hpa] using hpmono.monotone hle'
      have hs_a : (s : ℝ) < a := lt_of_lt_of_le hs' hle
      have hu_a : (u : ℝ) < a := lt_of_lt_of_le hu' hle
      have hgoal := hposc ⟨(i : ℕ), h⟩ ⟨s, s.2.1, hs_a.le⟩ ⟨u, u.2.1, hu_a.le⟩
        (by rw [← hp_cast, ← htc]; exact hs)
        (by rw [← hp_succ, ← hts]; exact hs')
        (by rw [← hp_cast, ← htc]; exact hu)
        (by rw [← hp_succ, ← hts]; exact hu')
      have hdist : dist (f s) (f u) =
          dist ((restrict haT.le f) ⟨s, s.2.1, hs_a.le⟩)
            ((restrict haT.le f) ⟨u, u.2.1, hu_a.le⟩) := rfl
      rw [hdist]
      exact hgoal.le
    · by_cases hEq : (i : ℕ) = r₁
      · have h1 : ((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_castSucc]; omega
        have h2 : ¬ ((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_succ]; omega
        have htc : t i.castSucc = a := by
          rw [ht_left _ h1]
          have hidx : (⟨((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ), by omega⟩ : Fin (r₁ + 1)) =
              Fin.last r₁ := by
            ext
            simp only [Fin.val_castSucc, Fin.val_last]
            omega
          rw [hidx, hpa]
        have hts : t i.succ = a + q (Fin.succ (⟨0, hr₂⟩ : Fin r₂)) := by
          rw [ht_right _ h2]
          have hidx : (⟨((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) - r₁, by omega⟩ : Fin (r₂ + 1)) =
              Fin.succ (⟨0, hr₂⟩ : Fin r₂) := by
            ext
            simp only [Fin.val_succ]
            omega
          rw [hidx]
        have hs_a : a ≤ (s : ℝ) := by rw [← htc]; exact hs
        have hu_a : a ≤ (u : ℝ) := by rw [← htc]; exact hu
        have hs_lo : 0 ≤ (s : ℝ) - a := by linarith [hs_a]
        have hu_lo : 0 ≤ (u : ℝ) - a := by linarith [hu_a]
        have hs_hi : (s : ℝ) - a < q (Fin.succ (⟨0, hr₂⟩ : Fin r₂)) := by
          rw [hts] at hs'
          linarith
        have hu_hi : (u : ℝ) - a < q (Fin.succ (⟨0, hr₂⟩ : Fin r₂)) := by
          rw [hts] at hu'
          linarith
        have hs_T : (s : ℝ) - a ≤ T - a := by linarith [s.2.2]
        have hu_T : (u : ℝ) - a ≤ T - a := by linarith [u.2.2]
        let s' : Icc (0 : ℝ) (T - a) := ⟨(s : ℝ) - a, hs_lo, hs_T⟩
        let u' : Icc (0 : ℝ) (T - a) := ⟨(u : ℝ) - a, hu_lo, hu_T⟩
        have hq_cast : q (Fin.castSucc (⟨0, hr₂⟩ : Fin r₂)) = 0 := hq0
        have hgoal := hqosc ⟨0, hr₂⟩ s' u'
          (by rw [hq_cast]; exact hs_lo)
          (by exact hs_hi)
          (by rw [hq_cast]; exact hu_lo)
          (by exact hu_hi)
        have hfs : f s = f ⟨a, ha0.le, haT.le⟩ + shiftIncrement ha0.le haT.le f s' := by
          have h' : shiftIncrement ha0.le haT.le f s' = f s - f ⟨a, ha0.le, haT.le⟩ :=
            shiftIncrement_apply_eq ha0.le haT.le f s hs_a
          linarith
        have hfu : f u = f ⟨a, ha0.le, haT.le⟩ + shiftIncrement ha0.le haT.le f u' := by
          have h' : shiftIncrement ha0.le haT.le f u' = f u - f ⟨a, ha0.le, haT.le⟩ :=
            shiftIncrement_apply_eq ha0.le haT.le f u hu_a
          linarith
        rw [hfs, hfu]
        simpa only [dist_add_left] using hgoal.le
      · have h1 : ¬ ((i.castSucc : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_castSucc]; omega
        have h2 : ¬ ((i.succ : Fin (r₁ + r₂ + 1)) : ℕ) ≤ r₁ := by
          simp only [Fin.val_succ]; omega
        let k : Fin r₂ := ⟨(i : ℕ) - r₁, by omega⟩
        have htc : t i.castSucc = a + q (Fin.castSucc k) := by
          rw [ht_right _ h1]
          apply congrArg (fun x => a + q x)
          ext
          simp only [Fin.val_castSucc, k]
        have hts : t i.succ = a + q (Fin.succ k) := by
          rw [ht_right _ h2]
          apply congrArg (fun x => a + q x)
          ext
          simp only [Fin.val_succ, k]
          omega
        have hzero : (0 : Fin (r₂ + 1)) ≤ Fin.castSucc k := Fin.zero_le _
        have hqk_nonneg : 0 ≤ q (Fin.castSucc k) := by
          have hmono := hqmono.monotone hzero
          rwa [hq0] at hmono
        have hs_a : a ≤ (s : ℝ) := by
          have : a ≤ t i.castSucc := by rw [htc]; linarith
          exact this.trans hs
        have hu_a : a ≤ (u : ℝ) := by
          have : a ≤ t i.castSucc := by rw [htc]; linarith
          exact this.trans hu
        have hs_lo : q (Fin.castSucc k) ≤ (s : ℝ) - a := by
          have := hs
          rw [htc] at this
          linarith
        have hu_lo : q (Fin.castSucc k) ≤ (u : ℝ) - a := by
          have := hu
          rw [htc] at this
          linarith
        have hs_hi : (s : ℝ) - a < q (Fin.succ k) := by
          have := hs'
          rw [hts] at this
          linarith
        have hu_hi : (u : ℝ) - a < q (Fin.succ k) := by
          have := hu'
          rw [hts] at this
          linarith
        have hs_T : (s : ℝ) - a ≤ T - a := by linarith [s.2.2]
        have hu_T : (u : ℝ) - a ≤ T - a := by linarith [u.2.2]
        have hs_lo0 : 0 ≤ (s : ℝ) - a := by linarith [hs_a]
        have hu_lo0 : 0 ≤ (u : ℝ) - a := by linarith [hu_a]
        let s' : Icc (0 : ℝ) (T - a) := ⟨(s : ℝ) - a, hs_lo0, hs_T⟩
        let u' : Icc (0 : ℝ) (T - a) := ⟨(u : ℝ) - a, hu_lo0, hu_T⟩
        have hgoal := hqosc k s' u' hs_lo hs_hi hu_lo hu_hi
        have hfs : f s = f ⟨a, ha0.le, haT.le⟩ + shiftIncrement ha0.le haT.le f s' := by
          have h' : shiftIncrement ha0.le haT.le f s' = f s - f ⟨a, ha0.le, haT.le⟩ :=
            shiftIncrement_apply_eq ha0.le haT.le f s hs_a
          linarith
        have hfu : f u = f ⟨a, ha0.le, haT.le⟩ + shiftIncrement ha0.le haT.le f u' := by
          have h' : shiftIncrement ha0.le haT.le f u' = f u - f ⟨a, ha0.le, haT.le⟩ :=
            shiftIncrement_apply_eq ha0.le haT.le f u hu_a
          linarith
        rw [hfs, hfu]
        simpa only [dist_add_left] using hgoal.le
  have hmod := cadlagModulus_le_of_partition f hεη.le t ht0 htlast htmono htstep htosc
  linarith


/-- Addition is compatible with upper limits of nonnegative extended-real sequences. -/
private theorem limsup_add_le_ennreal {α : Type*} (f : Filter α) (u v : α → ℝ≥0∞) :
    limsup (fun i => u i + v i) f ≤ limsup u f + limsup v f := by
  rw [limsup_eq_iInf_iSup (u := u), limsup_eq_iInf_iSup (u := v), ENNReal.iInf₂_add]
  simp_rw [ENNReal.add_iInf₂]
  refine le_iInf₂ fun s hs => le_iInf₂ fun t ht => ?_
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hs, ht] with i hi hj
  exact add_le_add (le_iSup₂_of_le i hi le_rfl) (le_iSup₂_of_le i hj le_rfl)

/-- Laws of paths on `[0,1]` are tight as soon as the laws of the paths on `[0,a]` and of their increments
after time `a` are tight. -/
theorem isTightMeasureSet_range_of_restrict_shiftIncrement {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (Q : ℕ → Measure (D 1 ℝ)) [∀ n, IsProbabilityMeasure (Q n)]
    (h₁ : IsTightMeasureSet (range fun n => (Q n).map (restrict ha1.le)))
    (h₂ : IsTightMeasureSet (range fun n => (Q n).map (shiftIncrement ha0.le ha1.le))) :
    IsTightMeasureSet (range Q) := by
  let P : ℕ → ProbabilityMeasure (D 1 ℝ) := fun n => ⟨Q n, inferInstance⟩
  let P₁ : ℕ → ProbabilityMeasure (D a ℝ) :=
    fun n => ⟨(Q n).map (restrict ha1.le), inferInstance⟩
  let P₂ : ℕ → ProbabilityMeasure (D (1 - a) ℝ) :=
    fun n => ⟨(Q n).map (shiftIncrement ha0.le ha1.le), inferInstance⟩
  obtain ⟨hbdd₁, hmod₁⟩ :=
    (isTightMeasureSet_range_iff_limsup (T := a) (E := ℝ) ha0 P₁).mp
      (by simpa only [P₁, ProbabilityMeasure.coe_mk] using h₁)
  obtain ⟨hbdd₂, hmod₂⟩ :=
    (isTightMeasureSet_range_iff_limsup (T := 1 - a) (E := ℝ) (by linarith) P₂).mp
      (by simpa only [P₂, ProbabilityMeasure.coe_mk] using h₂)
  have hbdd : ∀ η > 0, ∃ K : Set ℝ, Bornology.IsBounded K ∧
      limsup (fun n => Q n {f | ∃ t, f t ∉ K}) atTop ≤ ENNReal.ofReal η := by
    intro η hη
    obtain ⟨K₁, hK₁, hlim₁⟩ := hbdd₁ (η / 2) (half_pos hη)
    obtain ⟨K₂, hK₂, hlim₂⟩ := hbdd₂ (η / 2) (half_pos hη)
    obtain ⟨C₁, hC₁⟩ := hK₁.subset_closedBall (0 : ℝ)
    obtain ⟨C₂, hC₂⟩ := hK₂.subset_closedBall (0 : ℝ)
    let R := max C₁ 0 + max C₂ 0
    let K : Set ℝ := Metric.closedBall (0 : ℝ) R
    have hKR : Bornology.IsBounded K := by
      simp only [K]
      exact Metric.isBounded_closedBall
    refine ⟨K, hKR, ?_⟩
    have hK₁C : ∀ x ∈ K₁, |x| ≤ max C₁ 0 := by
      intro x hx
      have hx' : dist x 0 ≤ C₁ := hC₁ hx
      have hxC : |x| ≤ C₁ := by simpa [Real.dist_eq] using hx'
      exact hxC.trans (le_max_left _ _)
    have hK₂C : ∀ y ∈ K₂, |y| ≤ max C₂ 0 := by
      intro y hy
      have hy' : dist y 0 ≤ C₂ := hC₂ hy
      have hyC : |y| ≤ C₂ := by simpa [Real.dist_eq] using hy'
      exact hyC.trans (le_max_left _ _)
    have hsubset : {f : D 1 ℝ | ∃ t, f t ∉ K} ⊆
        (restrict ha1.le) ⁻¹' {g : D a ℝ | ∃ t, g t ∉ K₁} ∪
        (shiftIncrement ha0.le ha1.le) ⁻¹' {h : D (1 - a) ℝ | ∃ t, h t ∉ K₂} := by
      rintro f ⟨t, ht⟩
      have htK : R < |f t| := by
        have hnot : f t ∉ Metric.closedBall (0 : ℝ) R := ht
        rw [Metric.mem_closedBall, not_le] at hnot
        simpa [Real.dist_eq] using hnot
      by_cases hta : (t : ℝ) ≤ a
      · left
        refine ⟨⟨t, t.2.1, hta⟩, ?_⟩
        have hrestr : (restrict ha1.le f) ⟨t, t.2.1, hta⟩ = f t := rfl
        rw [hrestr]
        intro hmem
        have hle := hK₁C (f t) hmem
        have hR : max C₁ 0 ≤ R := le_add_of_nonneg_right (le_max_right _ _)
        linarith
      · have hta' : a < (t : ℝ) := not_le.mp hta
        by_cases hfa : f ⟨a, ha0.le, ha1.le⟩ ∈ K₁
        · right
          have hfa' : |f ⟨a, ha0.le, ha1.le⟩| ≤ max C₁ 0 := hK₁C _ hfa
          have hinc : shiftIncrement ha0.le ha1.le f
              ⟨(t : ℝ) - a, by linarith [t.2.1], by linarith [t.2.2]⟩ =
              f t - f ⟨a, ha0.le, ha1.le⟩ :=
            shiftIncrement_apply_eq ha0.le ha1.le f t hta'.le
          refine ⟨⟨(t : ℝ) - a, by linarith [t.2.1], by linarith [t.2.2]⟩, ?_⟩
          intro hmem
          have hinc' : |shiftIncrement ha0.le ha1.le f
              ⟨(t : ℝ) - a, by linarith [t.2.1], by linarith [t.2.2]⟩| ≤ max C₂ 0 :=
            hK₂C _ hmem
          rw [hinc] at hinc'
          have htri : |f t| ≤ |f t - f ⟨a, ha0.le, ha1.le⟩| + |f ⟨a, ha0.le, ha1.le⟩| := by
            calc
              |f t| = |(f t - f ⟨a, ha0.le, ha1.le⟩) + f ⟨a, ha0.le, ha1.le⟩| := by ring_nf
              _ ≤ |f t - f ⟨a, ha0.le, ha1.le⟩| + |f ⟨a, ha0.le, ha1.le⟩| := abs_add_le _ _
          linarith [hfa']
        · left
          refine ⟨⟨a, ha0.le, le_rfl⟩, ?_⟩
          have hrestr : (restrict ha1.le f) ⟨a, ha0.le, le_rfl⟩ = f ⟨a, ha0.le, ha1.le⟩ := rfl
          rw [hrestr]
          exact hfa
    have hpt : ∀ n, Q n {f : D 1 ℝ | ∃ t, f t ∉ K} ≤
        (Q n).map (restrict ha1.le) {g : D a ℝ | ∃ t, g t ∉ K₁} +
        (Q n).map (shiftIncrement ha0.le ha1.le) {h : D (1 - a) ℝ | ∃ t, h t ∉ K₂} := by
      intro n
      calc
        Q n {f : D 1 ℝ | ∃ t, f t ∉ K}
            ≤ Q n ((restrict ha1.le) ⁻¹' {g : D a ℝ | ∃ t, g t ∉ K₁} ∪
                (shiftIncrement ha0.le ha1.le) ⁻¹' {h : D (1 - a) ℝ | ∃ t, h t ∉ K₂}) :=
              measure_mono hsubset
        _ ≤ Q n ((restrict ha1.le) ⁻¹' {g : D a ℝ | ∃ t, g t ∉ K₁}) +
            Q n ((shiftIncrement ha0.le ha1.le) ⁻¹' {h : D (1 - a) ℝ | ∃ t, h t ∉ K₂}) :=
              measure_union_le _ _
        _ ≤ (Q n).map (restrict ha1.le) {g : D a ℝ | ∃ t, g t ∉ K₁} +
            (Q n).map (shiftIncrement ha0.le ha1.le) {h : D (1 - a) ℝ | ∃ t, h t ∉ K₂} :=
              add_le_add (Measure.le_map_apply (μ := Q n) (measurable_restrict ha1.le).aemeasurable _)
                (Measure.le_map_apply (μ := Q n) (measurable_shiftIncrement ha0.le ha1.le).aemeasurable _)
    calc
      limsup (fun n => Q n {f : D 1 ℝ | ∃ t, f t ∉ K}) atTop
          ≤ limsup (fun n => (Q n).map (restrict ha1.le) {g : D a ℝ | ∃ t, g t ∉ K₁} +
              (Q n).map (shiftIncrement ha0.le ha1.le) {h : D (1 - a) ℝ | ∃ t, h t ∉ K₂}) atTop :=
            limsup_le_limsup (Eventually.of_forall hpt)
      _ ≤ limsup (fun n => (Q n).map (restrict ha1.le) {g : D a ℝ | ∃ t, g t ∉ K₁}) atTop +
          limsup (fun n => (Q n).map (shiftIncrement ha0.le ha1.le)
              {h : D (1 - a) ℝ | ∃ t, h t ∉ K₂}) atTop :=
            limsup_add_le_ennreal (α := ℕ) atTop _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
            add_le_add (by simpa only [P₁, ProbabilityMeasure.coe_mk] using hlim₁) (by simpa only [P₂, ProbabilityMeasure.coe_mk] using hlim₂)
      _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
  have hmod : ∀ ε > 0, ∀ η > 0, ∃ δ, 0 < δ ∧ δ < 1 ∧
      limsup (fun n => Q n {f | ε < cadlagModulus f δ}) atTop ≤ ENNReal.ofReal η := by
    intro ε hε η hη
    obtain ⟨δ₁, hδ₁, hδ₁a, hlim₁⟩ := hmod₁ ε hε (η / 2) (half_pos hη)
    obtain ⟨δ₂, hδ₂, hδ₂T, hlim₂⟩ := hmod₂ ε hε (η / 2) (half_pos hη)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, (min_le_left _ _).trans_lt (hδ₁a.trans ha1), ?_⟩
    have hsubset : {f : D 1 ℝ | ε < cadlagModulus f (min δ₁ δ₂)} ⊆
        (restrict ha1.le) ⁻¹' {g : D a ℝ | ε < cadlagModulus g δ₁} ∪
        (shiftIncrement ha0.le ha1.le) ⁻¹' {h : D (1 - a) ℝ | ε < cadlagModulus h δ₂} := by
      intro f hf
      by_contra hnot
      have h1 : cadlagModulus (restrict ha1.le f) δ₁ ≤ ε := by
        by_contra hlt
        exact hnot (Or.inl (not_le.mp hlt))
      have h2 : cadlagModulus (shiftIncrement ha0.le ha1.le f) δ₂ ≤ ε := by
        by_contra hlt
        exact hnot (Or.inr (not_le.mp hlt))
      have h := cadlagModulus_le_of_restrict_shiftIncrement ha0 ha1 f hδ₁ hδ₁a hδ₂ hδ₂T h1 h2
      exact (not_lt_of_ge h) hf
    have hpt : ∀ n, Q n {f : D 1 ℝ | ε < cadlagModulus f (min δ₁ δ₂)} ≤
        (Q n).map (restrict ha1.le) {g : D a ℝ | ε < cadlagModulus g δ₁} +
        (Q n).map (shiftIncrement ha0.le ha1.le) {h : D (1 - a) ℝ | ε < cadlagModulus h δ₂} := by
      intro n
      calc
        Q n {f : D 1 ℝ | ε < cadlagModulus f (min δ₁ δ₂)}
            ≤ Q n ((restrict ha1.le) ⁻¹' {g : D a ℝ | ε < cadlagModulus g δ₁} ∪
                (shiftIncrement ha0.le ha1.le) ⁻¹' {h : D (1 - a) ℝ | ε < cadlagModulus h δ₂}) :=
              measure_mono hsubset
        _ ≤ Q n ((restrict ha1.le) ⁻¹' {g : D a ℝ | ε < cadlagModulus g δ₁}) +
            Q n ((shiftIncrement ha0.le ha1.le) ⁻¹' {h : D (1 - a) ℝ | ε < cadlagModulus h δ₂}) :=
              measure_union_le _ _
        _ ≤ (Q n).map (restrict ha1.le) {g : D a ℝ | ε < cadlagModulus g δ₁} +
            (Q n).map (shiftIncrement ha0.le ha1.le) {h : D (1 - a) ℝ | ε < cadlagModulus h δ₂} :=
              add_le_add (Measure.le_map_apply (μ := Q n) (measurable_restrict ha1.le).aemeasurable _)
                (Measure.le_map_apply (μ := Q n) (measurable_shiftIncrement ha0.le ha1.le).aemeasurable _)
    calc
      limsup (fun n => Q n {f : D 1 ℝ | ε < cadlagModulus f (min δ₁ δ₂)}) atTop
          ≤ limsup (fun n => (Q n).map (restrict ha1.le) {g : D a ℝ | ε < cadlagModulus g δ₁} +
              (Q n).map (shiftIncrement ha0.le ha1.le)
                {h : D (1 - a) ℝ | ε < cadlagModulus h δ₂}) atTop :=
            limsup_le_limsup (Eventually.of_forall hpt)
      _ ≤ limsup (fun n => (Q n).map (restrict ha1.le) {g : D a ℝ | ε < cadlagModulus g δ₁}) atTop +
          limsup (fun n => (Q n).map (shiftIncrement ha0.le ha1.le)
              {h : D (1 - a) ℝ | ε < cadlagModulus h δ₂}) atTop :=
            limsup_add_le_ennreal (α := ℕ) atTop _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) :=
            add_le_add (by simpa only [P₁, ProbabilityMeasure.coe_mk] using hlim₁) (by simpa only [P₂, ProbabilityMeasure.coe_mk] using hlim₂)
      _ = ENNReal.ofReal η := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
  exact (isTightMeasureSet_range_iff_limsup (T := 1) (E := ℝ) (by norm_num) P).mpr
    (by simpa only [P, ProbabilityMeasure.coe_mk] using ⟨hbdd, hmod⟩)

end LevyMaps
