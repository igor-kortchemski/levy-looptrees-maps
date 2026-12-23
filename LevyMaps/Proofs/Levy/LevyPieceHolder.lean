module

public import LevyMaps.Proofs.Levy.PieceHolder
public import LevyMaps.Proofs.Levy.TruncatedMaximal

/-!
# Small oscillation of a Lévy process outside few jumps
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BlumenthalGetoor
open scoped NNReal ENNReal unitInterval

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}

private lemma leftLim_DLoc_shift_eval (f : DLoc) {p r : ℝ≥0} (hpr : p < r) :
    Function.leftLim (fun u => DLoc.eval u (DLoc.shift p f)) (r - p) =
      Function.leftLim (fun u => DLoc.eval u f) r - DLoc.eval p f := by
  let t : ℝ≥0 := r - p
  have htpos : 0 < t := tsub_pos_of_lt hpr
  have hsum : p + t = r := add_tsub_cancel_of_le hpr.le
  have hne : NeBot (𝓝[<] t) :=
    nhdsLT_neBot_of_exists_lt (α := ℝ≥0) ⟨0, htpos⟩
  apply leftLim_eq_of_tendsto (a := t)
  have hf : Tendsto (fun u : ℝ≥0 => DLoc.eval u f) (𝓝[<] r)
      (𝓝 (Function.leftLim (fun u => DLoc.eval u f) r)) :=
    f.2.tendsto_nhdsLT_leftLim r
  let φ : ℝ≥0 → ℝ≥0 := fun u => p + u
  have hφ : Tendsto φ (𝓝[<] t) (𝓝[<] r) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Continuous φ := continuous_const.add continuous_id
      have h := hc.tendsto t
      rw [show φ t = r from hsum] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      change (u : ℝ≥0) < t at hu
      change p + u < r
      calc p + u < p + t := add_lt_add_right hu p
        _ = r := hsum
  have hcomp := hf.comp hφ
  have hsub := hcomp.sub_const (DLoc.eval p f)
  refine hsub.congr' ?_
  filter_upwards with u
  rfl

private lemma pathJump_DLoc_shift_eval (f : DLoc) {p r : ℝ≥0} (hpr : p < r) :
    pathJump (DLoc.shift p f) (r - p) = pathJump f r := by
  unfold pathJump
  rw [leftLim_DLoc_shift_eval f hpr]
  change (DLoc.eval (p + (r - p)) f - DLoc.eval p f) -
      (Function.leftLim (fun u => DLoc.eval u f) r - DLoc.eval p f) = _
  rw [add_tsub_cancel_of_le hpr.le]
  ring

private lemma pathJump_DLoc_zero (f : DLoc) : pathJump f 0 = 0 := by
  unfold pathJump
  have hbot : IsBot (0 : ℝ≥0) := fun u => u.2
  rw [leftLim_eq_of_isBot hbot]
  simp

private lemma removeJumps_shift_sub_eq {x : ℝ} (f : DLoc) {s u v : ℝ≥0} (huv : u ≤ v)
    (hno : ∀ t ∈ bigJumpTimes x (DLoc.shift s f) v, ¬ (u < t)) :
    removeJumps x (DLoc.shift s f) v - removeJumps x (DLoc.shift s f) u =
      DLoc.eval (s + v) f - DLoc.eval (s + u) f := by
  have hset : bigJumpTimes x (DLoc.shift s f) u = bigJumpTimes x (DLoc.shift s f) v := by
    ext t
    constructor
    · intro ht
      exact ⟨le_trans ht.1 huv, ht.2⟩
    · intro ht
      exact ⟨by by_contra htu; exact hno t ht (lt_of_not_ge htu), ht.2⟩
  unfold removeJumps
  rw [hset]
  change (DLoc.eval v (DLoc.shift s f) -
      ∑ᶠ t ∈ bigJumpTimes x (DLoc.shift s f) v, pathJump (DLoc.shift s f) t) -
    (DLoc.eval u (DLoc.shift s f) -
      ∑ᶠ t ∈ bigJumpTimes x (DLoc.shift s f) v, pathJump (DLoc.shift s f) t) =
    DLoc.eval (s + v) f - DLoc.eval (s + u) f
  have hval : DLoc.eval v (DLoc.shift s f) - DLoc.eval u (DLoc.shift s f) =
      DLoc.eval (s + v) f - DLoc.eval (s + u) f := by
    change (DLoc.eval (s + v) f - DLoc.eval s f) -
      (DLoc.eval (s + u) f - DLoc.eval s f) = _
    ring
  linarith

private lemma hasPieces_cell (f : DLoc) {s0 τ : ℝ≥0} (hsτ : (s0 : ℝ) + (τ : ℝ) ≤ 1)
    {x Km : ℝ}
    (hbound : ∀ r : ℝ≥0, r ≤ τ → |removeJumps x (DLoc.shift s0 f) r| ≤ Km)
    {N : ℕ} (hcard : (bigJumpTimes x (DLoc.shift s0 f) τ).encard < (N : ℕ∞)) :
    HasPieces (fun u : I => DLoc.restrict 1 f u)
      ⟨(s0 : ℝ), s0.coe_nonneg, by linarith [τ.coe_nonneg, hsτ]⟩
      ⟨((s0 + τ : ℝ≥0) : ℝ), by positivity, by
        change (s0 : ℝ) + (τ : ℝ) ≤ 1
        exact hsτ⟩
      N (2 * Km) := by
  classical
  let Y : DLoc := DLoc.shift s0 f
  let Js : Set ℝ≥0 := bigJumpTimes x Y τ
  have hfin : Js.Finite := Set.encard_lt_top_iff.mp (lt_of_lt_of_le hcard le_top)
  let sI : I := ⟨(s0 : ℝ), s0.coe_nonneg, by linarith [τ.coe_nonneg, hsτ]⟩
  let tI : I := ⟨((s0 + τ : ℝ≥0) : ℝ), by positivity, by
    change (s0 : ℝ) + (τ : ℝ) ≤ 1
    exact hsτ⟩
  let K : Finset I := hfin.toFinset.attach.image (fun r : {r // r ∈ hfin.toFinset} =>
    ⟨(s0 : ℝ) + (r.1 : ℝ), by positivity,
      by
        have hr : (r.1 : ℝ) ≤ (τ : ℝ) :=
          (hfin.mem_toFinset.mp r.2).1
        linarith [hsτ]⟩)
  have hcardK : K.card ≤ N := by
    have hcard_lt : hfin.toFinset.card < N := by
      have h := hcard
      rw [hfin.encard_eq_coe_toFinset_card] at h
      exact ENat.natCast_lt_natCast.mp h
    have hle : K.card ≤ hfin.toFinset.card := by
      calc
        K.card ≤ hfin.toFinset.attach.card := Finset.card_image_le
        _ = hfin.toFinset.card := Finset.card_attach
    exact hle.trans hcard_lt.le
  refine ⟨K, hcardK, ?_⟩
  intro u v hsu huv hvt hsep
  let au : ℝ≥0 := ⟨(u : ℝ) - (s0 : ℝ), sub_nonneg.mpr (by exact_mod_cast hsu)⟩
  let av : ℝ≥0 := ⟨(v : ℝ) - (s0 : ℝ), sub_nonneg.mpr (by
    have : (s0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hsu
    have : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    linarith)⟩
  have hau_le_av : au ≤ av := by
    apply NNReal.coe_le_coe.mp
    change (u : ℝ) - (s0 : ℝ) ≤ (v : ℝ) - (s0 : ℝ)
    have : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    linarith
  have hvt_real : (v : ℝ) ≤ (s0 : ℝ) + (τ : ℝ) := by
    have := hvt
    change (v : ℝ) ≤ ((s0 + τ : ℝ≥0) : ℝ) at this
    simpa using this
  have hav_le_tau : av ≤ τ := by
    apply NNReal.coe_le_coe.mp
    change (v : ℝ) - (s0 : ℝ) ≤ (τ : ℝ)
    linarith
  have hau_le_tau : au ≤ τ := le_trans hau_le_av hav_le_tau
  have hu_eq : (⟨(u : ℝ), u.2.1⟩ : ℝ≥0) = s0 + au := by
    apply NNReal.coe_inj.mp
    change (u : ℝ) = (s0 : ℝ) + ((u : ℝ) - (s0 : ℝ))
    ring
  have hv_eq : (⟨(v : ℝ), v.2.1⟩ : ℝ≥0) = s0 + av := by
    apply NNReal.coe_inj.mp
    change (v : ℝ) = (s0 : ℝ) + ((v : ℝ) - (s0 : ℝ))
    ring
  have hno : ∀ t ∈ bigJumpTimes x Y av, ¬ (au < t) := by
    intro t ht hlt
    have ht_tau : t ∈ Js := ⟨le_trans ht.1 hav_le_tau, ht.2⟩
    have hmem : (⟨(s0 : ℝ) + (t : ℝ), add_nonneg s0.coe_nonneg t.coe_nonneg,
        by
          have ht' : (t : ℝ) ≤ (τ : ℝ) := ht_tau.1
          linarith [hsτ]⟩ : I) ∈ K := by
      simp only [K, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨t, hfin.mem_toFinset.mpr ht_tau, ?_⟩
      apply Subtype.ext
      simp
    have hltu : u < (⟨(s0 : ℝ) + (t : ℝ), add_nonneg s0.coe_nonneg t.coe_nonneg,
        by
          have ht' : (t : ℝ) ≤ (τ : ℝ) := ht_tau.1
          linarith [hsτ]⟩ : I) := by
      change (u : ℝ) < (s0 : ℝ) + (t : ℝ)
      have hau : (au : ℝ) = (u : ℝ) - (s0 : ℝ) := rfl
      have hlt' : (au : ℝ) < (t : ℝ) := by exact_mod_cast hlt
      linarith
    have hle_v : (⟨(s0 : ℝ) + (t : ℝ), add_nonneg s0.coe_nonneg t.coe_nonneg,
        by
          have ht' : (t : ℝ) ≤ (τ : ℝ) := ht_tau.1
          linarith [hsτ]⟩ : I) ≤ v := by
      change (s0 : ℝ) + (t : ℝ) ≤ (v : ℝ)
      have ht' : (t : ℝ) ≤ (av : ℝ) := ht.1
      have hav : (av : ℝ) = (v : ℝ) - (s0 : ℝ) := rfl
      linarith
    exact hsep _ hmem ⟨hltu, hle_v⟩
  have hsub := removeJumps_shift_sub_eq (x := x) f (s := s0) (u := au) (v := av) hau_le_av hno
  have hdiff : |DLoc.restrict 1 f v - DLoc.restrict 1 f u| =
      |removeJumps x Y av - removeJumps x Y au| := by
    rw [show DLoc.restrict 1 f v = DLoc.eval (s0 + av) f from by
          change f.1 ⟨(v : ℝ), v.2.1⟩ = _
          rw [← hv_eq]
          rfl,
        show DLoc.restrict 1 f u = DLoc.eval (s0 + au) f from by
          change f.1 ⟨(u : ℝ), u.2.1⟩ = _
          rw [← hu_eq]
          rfl,
        ← hsub]
  rw [hdiff]
  have hb_v := hbound av hav_le_tau
  have hb_u := hbound au hau_le_tau
  have htri : |removeJumps x Y av - removeJumps x Y au| ≤
      |removeJumps x Y av| + |removeJumps x Y au| := by
    simpa [sub_eq_add_neg, abs_neg] using
      abs_add_le (removeJumps x Y av) (-removeJumps x Y au)
  linarith

private noncomputable def pieceCellLen (n : ℕ) : ℝ≥0 :=
  ⟨(2 : ℝ) ^ (-(n : ℝ)),
    (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(n : ℝ))).le⟩

private noncomputable def pieceGridStart (n i : ℕ) : ℝ≥0 :=
  ⟨(i : ℝ) * (pieceCellLen n : ℝ),
    mul_nonneg (Nat.cast_nonneg i) (pieceCellLen n).coe_nonneg⟩

private noncomputable def pieceκ (a : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ ((n : ℝ) * a)

private lemma pieceCellLen_coe (n : ℕ) :
    (pieceCellLen n : ℝ) = (2 : ℝ) ^ (-(n : ℝ)) := rfl

private lemma pieceCellLen_pos (n : ℕ) : 0 < (pieceCellLen n : ℝ) :=
  Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(n : ℝ))

private lemma pieceCellLen_inv (n : ℕ) :
    ((pieceCellLen n : ℝ))⁻¹ = (2 : ℝ) ^ n := by
  change ((2 : ℝ) ^ (-(n : ℝ)))⁻¹ = (2 : ℝ) ^ n
  rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (-(n : ℝ))]
  rw [neg_neg]
  exact Real.rpow_natCast 2 n

private lemma nnatCast_pow_two (n : ℕ) : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by
  rw [Nat.cast_pow]
  norm_num

private lemma pieceGridStart_add_cellLen_le (n i : ℕ) (hi : i < 2 ^ n) :
    ((pieceGridStart n i + pieceCellLen n : ℝ≥0) : ℝ) ≤ 1 := by
  change (i : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) + (2 : ℝ) ^ (-(n : ℝ)) ≤ 1
  have hsucc : (i : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
    have hnat : i + 1 ≤ 2 ^ n := Nat.succ_le_of_lt hi
    rw [← nnatCast_pow_two n]
    exact_mod_cast hnat
  calc
    (i : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) + (2 : ℝ) ^ (-(n : ℝ))
        = ((i : ℝ) + 1) * (2 : ℝ) ^ (-(n : ℝ)) := by ring
    _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ (-(n : ℝ)) :=
        mul_le_mul_of_nonneg_right hsucc (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(n : ℝ)))
    _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
        rw [Real.rpow_natCast]
    _ = (2 : ℝ) ^ ((n : ℝ) + -(n : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    _ = 1 := by simp

private lemma pieceCellLen_add_eq_grid (n i : ℕ) :
    ((pieceGridStart n i + pieceCellLen n : ℝ≥0) : ℝ) =
      (pieceGridStart n (i + 1) : ℝ) := by
  change (i : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) + (2 : ℝ) ^ (-(n : ℝ)) =
    ((i + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(n : ℝ))
  push_cast
  ring

private lemma cell_weight_eq (a η δ : ℝ) (N n : ℕ) :
    ((pieceCellLen n : ℝ) ^ N) * (pieceκ a n) ^ ((N : ℝ) * (η + δ)) =
      (2 : ℝ) ^ (-(n : ℝ) * ((N : ℝ) * (1 - a * (η + δ)))) := by
  rw [pieceCellLen_coe]
  unfold pieceκ
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(n : ℝ))) N]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private lemma union_weight_eq (a η δ : ℝ) (N n : ℕ) :
    ((2 : ℝ) ^ n) * (((pieceCellLen n : ℝ) ^ N) *
        (pieceκ a n) ^ ((N : ℝ) * (η + δ))) =
      ((2 : ℝ) ^ (-((N : ℝ) * (1 - a * (η + δ)) - 1))) ^ n := by
  rw [cell_weight_eq]
  rw [← Real.rpow_natCast (2 : ℝ) n]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-((N : ℝ) * (1 - a * (η + δ)) - 1))) n]
  rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private lemma exists_dyadic_level {L : ℝ} (hL0 : 0 < L) (hL1 : L ≤ 1) :
    ∃ n : ℕ, (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) < L ∧ L ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
  have hex : ∃ k : ℕ, 1 / L < (2 : ℝ) ^ k := by
    have ht : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
    obtain ⟨K, hK⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (1 / L + 1)))
    exact ⟨K, lt_of_lt_of_le (lt_add_one _) (hK K le_rfl)⟩
  let n := Nat.find hex
  have hn_lt : 1 / L < (2 : ℝ) ^ n := Nat.find_spec hex
  have hn_min : ∀ k < n, (2 : ℝ) ^ k ≤ 1 / L := by
    intro k hk
    by_contra h
    exact Nat.find_min hex hk (lt_of_not_ge h)
  have hn_pos : 0 < n := by
    by_contra hzero
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hzero
    have hle1 : (1 : ℝ) ≤ 1 / L := one_le_one_div hL0 hL1
    rw [hn0] at hn_lt
    simp at hn_lt
    have hle1' : (1 : ℝ) ≤ L⁻¹ := by simpa [one_div] using hle1
    linarith
  let m := n - 1
  have hm : m + 1 = n := Nat.sub_add_cancel hn_pos
  have h1 : (2 : ℝ) ^ m ≤ 1 / L := hn_min m (by omega)
  have h2 : 1 / L < (2 : ℝ) ^ (m + 1) := by
    simpa [hm] using hn_lt
  have hL_le : L ≤ (2 : ℝ) ^ (-(m : ℝ)) := by
    have hmul : (2 : ℝ) ^ m * L ≤ 1 := (le_div_iff₀ hL0).mp h1
    have hpowpos : 0 < (2 : ℝ) ^ m := by positivity
    have hinv : L ≤ ((2 : ℝ) ^ m)⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hpowpos).mpr (by linarith [mul_comm L ((2 : ℝ) ^ m)])
    calc
      L ≤ ((2 : ℝ) ^ m)⁻¹ := hinv
      _ = ((2 : ℝ) ^ (m : ℝ))⁻¹ := by rw [Real.rpow_natCast]
      _ = (2 : ℝ) ^ (-(m : ℝ)) := (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (m : ℝ)).symm
  have hL_lt : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) < L := by
    have h1_lt : 1 < (2 : ℝ) ^ (m + 1) * L := by
      exact (div_lt_iff₀ hL0).mp h2
    have hinv : ((2 : ℝ) ^ (m + 1))⁻¹ < L := by
      have hp : 0 < (2 : ℝ) ^ (m + 1) := by positivity
      have h : (1 : ℝ) / ((2 : ℝ) ^ (m + 1)) < L :=
        (div_lt_iff₀ hp).mpr (by linarith [mul_comm L ((2 : ℝ) ^ (m + 1))])
      simpa [one_div] using h
    calc
      (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ))
          = (2 : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) := rfl
      _ = ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ)))⁻¹ :=
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (((m + 1 : ℕ) : ℝ))
      _ = ((2 : ℝ) ^ (m + 1))⁻¹ := by rw [Real.rpow_natCast]
      _ < L := hinv
  exact ⟨m, hL_lt, hL_le⟩

private lemma cell_oscillation_le {a L Ch : ℝ} {N n : ℕ} (ha : 0 < a) (hN : 0 < N)
    (hL0 : 0 < L) (hLlow : (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) < L)
    (hCh : 4 * (N : ℝ) * (2 : ℝ) ^ a ≤ Ch) :
    4 * (N : ℝ) * (pieceκ a n)⁻¹ ≤ Ch * L ^ a := by
  have hpow2pos : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a
  have hkinv : (pieceκ a n)⁻¹ = (2 : ℝ) ^ (-((n : ℝ) * a)) := by
    unfold pieceκ
    rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hLpow : ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) ^ a < L ^ a :=
    Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-((n + 1 : ℕ) : ℝ))) hLlow ha
  have hLpow_eq : ((2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ))) ^ a =
      (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * a) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hpow_split : (2 : ℝ) ^ (-((n : ℝ) * a)) =
      (2 : ℝ) ^ a * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * a) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    ring
  have hcoef : 0 ≤ 4 * (N : ℝ) * (2 : ℝ) ^ a := by positivity
  calc
    4 * (N : ℝ) * (pieceκ a n)⁻¹
        = (4 * (N : ℝ) * (2 : ℝ) ^ a) *
            (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * a) := by
          rw [hkinv, hpow_split]
          ring
    _ ≤ (4 * (N : ℝ) * (2 : ℝ) ^ a) * L ^ a := by
          rw [hLpow_eq] at hLpow
          exact mul_le_mul_of_nonneg_left hLpow.le hcoef
    _ ≤ Ch * L ^ a := by
          exact mul_le_mul_of_nonneg_right hCh (Real.rpow_nonneg hL0.le a)

private lemma large_interval_bound {a M L Ch : ℝ} {n0 : ℕ}
    (ha : 0 < a) (hM : 0 ≤ M) (hLbig : (2 : ℝ) ^ (-(n0 : ℝ)) < L)
    (hCh : M * (2 : ℝ) ^ ((n0 : ℝ) * a) ≤ Ch) :
    M ≤ Ch * L ^ a := by
  have hL0 : 0 < L := lt_trans (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-(n0 : ℝ))) hLbig
  have hLpow : ((2 : ℝ) ^ (-(n0 : ℝ))) ^ a < L ^ a :=
    Real.rpow_lt_rpow (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(n0 : ℝ))) hLbig ha
  have hLpow_eq : ((2 : ℝ) ^ (-(n0 : ℝ))) ^ a =
      (2 : ℝ) ^ (-(n0 : ℝ) * a) := by
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hmul_one : (2 : ℝ) ^ ((n0 : ℝ) * a) * (2 : ℝ) ^ (-(n0 : ℝ) * a) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    simp
  have hcoef : 0 ≤ M * (2 : ℝ) ^ ((n0 : ℝ) * a) :=
    mul_nonneg hM (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((n0 : ℝ) * a))
  calc
    M = (M * (2 : ℝ) ^ ((n0 : ℝ) * a)) * (2 : ℝ) ^ (-(n0 : ℝ) * a) := by
          rw [mul_assoc, hmul_one, mul_one]
    _ ≤ (M * (2 : ℝ) ^ ((n0 : ℝ) * a)) * L ^ a := by
          rw [hLpow_eq] at hLpow
          exact mul_le_mul_of_nonneg_left hLpow.le hcoef
    _ ≤ Ch * L ^ a :=
          mul_le_mul_of_nonneg_right hCh (Real.rpow_nonneg hL0.le a)

private def CellGood (a : ℝ) (N n i : ℕ) (f : DLoc) : Prop :=
  (∀ u : ℝ≥0, u ≤ pieceCellLen n →
     |removeJumps (pieceκ a n)⁻¹ (DLoc.shift (pieceGridStart n i) f) u| ≤
       2 * (N : ℝ) * (pieceκ a n)⁻¹) ∧
  (bigJumpTimes (pieceκ a n)⁻¹ (DLoc.shift (pieceGridStart n i) f)
      (pieceCellLen n)).encard < (N : ℕ∞)

private theorem ae_eventually_cell_good (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a * upperIndex T.psi < 1) :
    ∀ᵐ ω ∂P, ∃ (N : ℕ) (n₀ : ℕ), 1 ≤ N ∧
      ∀ n ≥ n₀, ∀ i < 2 ^ n, CellGood a N n i (X ω) := by
  classical
  let η : ℝ := upperIndex T.psi
  let δ : ℝ := (1 - a * η) / (2 * a)
  have hnum : 0 < 1 - a * η := by linarith
  have hδpos : 0 < δ := div_pos hnum (mul_pos two_pos ha0)
  have haδ : a * δ = (1 - a * η) / 2 := by
    dsimp [δ]
    field_simp [ha0.ne']
  have hgap : 0 < 1 - a * (η + δ) := by
    have hEq : 1 - a * (η + δ) = (1 - a * η) / 2 := by nlinarith
    rw [hEq]
    positivity
  obtain ⟨N, hNgt⟩ := exists_nat_gt (1 / (1 - a * (η + δ)))
  have hNpos : 1 ≤ N := by
    have hpos : (0 : ℝ) < 1 / (1 - a * (η + δ)) := by positivity
    have hNreal : (0 : ℝ) < (N : ℝ) := lt_trans hpos hNgt
    have hNnat : (0 : ℕ) < N := by exact_mod_cast hNreal
    omega
  have hNexp : 1 < (N : ℝ) * (1 - a * (η + δ)) := by
    have h := mul_lt_mul_of_pos_right hNgt hgap
    rwa [one_div_mul_cancel hgap.ne'] at h
  obtain ⟨C, hCpos, hEst⟩ := exists_truncated_maximal_const (N := N) hNpos
  obtain ⟨κ₀, _hκ₀pos, hBound⟩ := hEst T hT δ hδpos
  let κ : ℕ → ℝ := fun n => pieceκ a n
  have hκ_tendsto : Tendsto κ atTop atTop := by
    dsimp [κ]
    unfold pieceκ
    have harg : Tendsto (fun n : ℕ => (n : ℝ) * a) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const ha0
    exact (tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)).comp harg
  obtain ⟨nκ, hnκ⟩ := eventually_atTop.mp (hκ_tendsto.eventually (eventually_ge_atTop κ₀))
  let badCell : ℕ → ℕ → Set Ω := fun n i =>
    {ω | (∃ u : ℝ≥0, u ≤ pieceCellLen n ∧
        2 * (N : ℝ) * (κ n)⁻¹ <
          |removeJumps (κ n)⁻¹ (DLoc.shift (pieceGridStart n i) (X ω)) u|) ∨
      (N : ℕ∞) ≤ (bigJumpTimes (κ n)⁻¹ (DLoc.shift (pieceGridStart n i) (X ω))
        (pieceCellLen n)).encard}
  let bad : ℕ → Set Ω := fun n =>
    if n < nκ then ∅ else ⋃ i ∈ Finset.range (2 ^ n), badCell n i
  let e : ℝ := (N : ℝ) * (1 - a * (η + δ)) - 1
  have hepos : 0 < e := by dsimp [e]; linarith
  let q : ℝ := (2 : ℝ) ^ (-e)
  have hqpos : 0 < q := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-e)
  have hqlt : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith)
  have hmeasure : ∀ n : ℕ, P (bad n) ≤ ENNReal.ofReal C * (ENNReal.ofReal q) ^ n := by
    intro n
    by_cases hn : n < nκ
    · have hzero : P (bad n) = 0 := by simp [bad, hn]
      rw [hzero]
      exact zero_le
    · have hnge : nκ ≤ n := Nat.le_of_not_gt hn
      have hκge : κ₀ ≤ κ n := hnκ n hnge
      have hsum_le : P (bad n) ≤
          ∑ i ∈ Finset.range (2 ^ n), P (badCell n i) := by
        have hbad : bad n = ⋃ i ∈ Finset.range (2 ^ n), badCell n i := by
          simp [bad, hn]
        rw [hbad]
        exact measure_biUnion_finset_le _ _
      have hcell_le : ∀ i ∈ Finset.range (2 ^ n),
          P (badCell n i) ≤ ENNReal.ofReal
            (C * ((pieceCellLen n : ℝ) ^ N) *
              (κ n) ^ ((N : ℝ) * (η + δ))) := by
        intro i _
        have hXi : IsLevyProcess T
            (fun ω => DLoc.shift (pieceGridStart n i) (X ω)) P :=
          hX.shift (pieceGridStart n i)
        have hb := hBound hXi (κ n) hκge (pieceCellLen n)
        have hsub : badCell n i ⊆
            {ω | ∃ u : ℝ≥0, u ≤ pieceCellLen n ∧
              2 * (N : ℝ) * (κ n)⁻¹ <
                |removeJumps (κ n)⁻¹
                  (DLoc.shift (pieceGridStart n i) (X ω)) u|} ∪
            {ω | (N : ℕ∞) ≤
              (bigJumpTimes (κ n)⁻¹
                (DLoc.shift (pieceGridStart n i) (X ω))
                (pieceCellLen n)).encard} := by
          intro ω hω
          rcases hω with h | h
          · exact Or.inl h
          · exact Or.inr h
        calc
          P (badCell n i) ≤
              P ({ω | ∃ u : ℝ≥0, u ≤ pieceCellLen n ∧
                2 * (N : ℝ) * (κ n)⁻¹ <
                  |removeJumps (κ n)⁻¹
                    (DLoc.shift (pieceGridStart n i) (X ω)) u|} ∪
                {ω | (N : ℕ∞) ≤
                  (bigJumpTimes (κ n)⁻¹
                    (DLoc.shift (pieceGridStart n i) (X ω))
                    (pieceCellLen n)).encard}) := measure_mono hsub
          _ ≤ P {ω | ∃ u : ℝ≥0, u ≤ pieceCellLen n ∧
                2 * (N : ℝ) * (κ n)⁻¹ <
                  |removeJumps (κ n)⁻¹
                    (DLoc.shift (pieceGridStart n i) (X ω)) u|} +
                P {ω | (N : ℕ∞) ≤
                  (bigJumpTimes (κ n)⁻¹
                    (DLoc.shift (pieceGridStart n i) (X ω))
                    (pieceCellLen n)).encard} := measure_union_le _ _
          _ ≤ ENNReal.ofReal
                (C * ((pieceCellLen n : ℝ) ^ N) *
                  (κ n) ^ ((N : ℝ) * (η + δ))) := hb
      calc
        P (bad n) ≤ ∑ i ∈ Finset.range (2 ^ n), P (badCell n i) := hsum_le
        _ ≤ ∑ i ∈ Finset.range (2 ^ n), ENNReal.ofReal
              (C * ((pieceCellLen n : ℝ) ^ N) *
                (κ n) ^ ((N : ℝ) * (η + δ))) := Finset.sum_le_sum hcell_le
        _ = ((2 ^ n : ℕ) : ℝ≥0∞) * ENNReal.ofReal
              (C * ((pieceCellLen n : ℝ) ^ N) *
                (κ n) ^ ((N : ℝ) * (η + δ))) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = ENNReal.ofReal ((2 : ℝ) ^ n) * ENNReal.ofReal
              (C * ((pieceCellLen n : ℝ) ^ N) *
                (κ n) ^ ((N : ℝ) * (η + δ))) := by
            congr 1
            rw [← ENNReal.ofReal_natCast, nnatCast_pow_two]
        _ = ENNReal.ofReal ((2 : ℝ) ^ n * (C * ((pieceCellLen n : ℝ) ^ N) *
                (κ n) ^ ((N : ℝ) * (η + δ)))) := by
            rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
        _ = ENNReal.ofReal (C * ((2 : ℝ) ^ n *
                (((pieceCellLen n : ℝ) ^ N) *
                  (κ n) ^ ((N : ℝ) * (η + δ))))) := by
            congr 1
            ring
        _ = ENNReal.ofReal C * ENNReal.ofReal ((2 : ℝ) ^ n *
                (((pieceCellLen n : ℝ) ^ N) *
                  (κ n) ^ ((N : ℝ) * (η + δ)))) := by
            rw [ENNReal.ofReal_mul hCpos.le]
        _ = ENNReal.ofReal C * ENNReal.ofReal (q ^ n) := by
            congr 1
            apply congrArg ENNReal.ofReal
            dsimp [q, κ, e]
            exact union_weight_eq a η δ N n
        _ = ENNReal.ofReal C * (ENNReal.ofReal q) ^ n := by
            rw [ENNReal.ofReal_pow hqpos.le]
  have hsum_ne_top : (∑' n, P (bad n)) ≠ ∞ := by
    have hbound_tsum :
        (∑' n, P (bad n)) ≤ ∑' n, ENNReal.ofReal C * (ENNReal.ofReal q) ^ n :=
      ENNReal.tsum_le_tsum hmeasure
    have hq_enn : ENNReal.ofReal q < 1 := (ENNReal.ofReal_lt_one).mpr hqlt
    have hgeom : (∑' n : ℕ, (ENNReal.ofReal q) ^ n) < ∞ :=
      tsum_geometric_lt_top.mpr hq_enn
    have hrhs : (∑' n : ℕ, ENNReal.ofReal C * (ENNReal.ofReal q) ^ n) < ∞ := by
      rw [ENNReal.tsum_mul_left]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgeom
    exact ne_top_of_lt (lt_of_le_of_lt hbound_tsum hrhs)
  filter_upwards [ae_eventually_notMem hsum_ne_top] with ω hω
  rw [eventually_atTop] at hω
  obtain ⟨n_ev, hn_ev⟩ := hω
  refine ⟨N, max n_ev nκ, hNpos, ?_⟩
  intro n hn i hi
  have hn_ev' : n_ev ≤ n := le_trans (le_max_left _ _) hn
  have hnκ' : nκ ≤ n := le_trans (le_max_right _ _) hn
  have hnotbad : ω ∉ bad n := hn_ev n hn_ev'
  have hnlt : ¬ n < nκ := not_lt.mpr hnκ'
  have hnot_elem : ¬ ∃ i, i ∈ Finset.range (2 ^ n) ∧ ω ∈ badCell n i := by
    simpa [bad, hnlt] using hnotbad
  have hnotcell : ω ∉ badCell n i := fun h => hnot_elem ⟨i, Finset.mem_range.mpr hi, h⟩
  have hnotA : ¬ (∃ u : ℝ≥0, u ≤ pieceCellLen n ∧
      2 * (N : ℝ) * (κ n)⁻¹ <
        |removeJumps (κ n)⁻¹ (DLoc.shift (pieceGridStart n i) (X ω)) u|) :=
    fun h => hnotcell (Or.inl h)
  have hnotB : ¬ (N : ℕ∞) ≤
      (bigJumpTimes (κ n)⁻¹ (DLoc.shift (pieceGridStart n i) (X ω))
        (pieceCellLen n)).encard :=
    fun h => hnotcell (Or.inr h)
  refine ⟨?_, lt_of_not_ge hnotB⟩
  intro u hu
  by_contra hle
  exact hnotA ⟨u, hu, lt_of_not_ge hle⟩

private lemma hasPieces_mono_bound {α : Type*} [LinearOrder α] {g : α → ℝ} {s t : α}
    {N : ℕ} {x x' : ℝ} (h : HasPieces g s t N x) (hxx : x ≤ x') :
    HasPieces g s t N x' := by
  obtain ⟨J, hJ, hb⟩ := h
  exact ⟨J, hJ, fun u v hsu huv hvt hsep => le_trans (hb u v hsu huv hvt hsep) hxx⟩

private lemma PieceHolder.mono_exponent {f : D 1 ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : PieceHolder f b) : PieceHolder f a := by
  obtain ⟨N, C, hC⟩ := h
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right _ _
  have hC_le : C ≤ C' := le_max_left _ _
  refine ⟨N, C', ?_⟩
  intro s t hst
  obtain ⟨J, hJcard, hJ⟩ := hC s t hst
  refine ⟨J, hJcard, ?_⟩
  intro u v hsu huv hvt hsep
  have hL : (t : ℝ) - (s : ℝ) ≤ 1 := by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    linarith
  have hL_nonneg : 0 ≤ (t : ℝ) - (s : ℝ) := by
    have : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    linarith
  have hb := hJ u v hsu huv hvt hsep
  by_cases hCneg : C ≤ 0
  · have hC'zero : C' = 0 := le_antisymm (max_le hCneg le_rfl) hC'_nonneg
    have hzero : C * ((t : ℝ) - (s : ℝ)) ^ b ≤ 0 := by
      exact mul_nonpos_of_nonpos_of_nonneg hCneg (Real.rpow_nonneg hL_nonneg b)
    rw [hC'zero, zero_mul]
    exact le_trans (le_trans hb hzero) (le_refl 0)
  · have hCpos : 0 < C := lt_of_not_ge hCneg
    have hC'_eq : C' = C := max_eq_left hCpos.le
    rw [hC'_eq]
    by_cases hL0 : (t : ℝ) - (s : ℝ) = 0
    · have hb0 : C * ((t : ℝ) - (s : ℝ)) ^ b = 0 := by
        have hbpos : 0 < b := lt_of_lt_of_le ha hab
        rw [hL0, Real.zero_rpow hbpos.ne', mul_zero]
      rw [hL0, Real.zero_rpow ha.ne', mul_zero]
      exact le_trans (by simpa [hb0] using hb) le_rfl
    · have hLpos : 0 < (t : ℝ) - (s : ℝ) := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
      have hpow_le : ((t : ℝ) - (s : ℝ)) ^ b ≤ ((t : ℝ) - (s : ℝ)) ^ a :=
        Real.rpow_le_rpow_of_exponent_ge hLpos hL hab
      have hmul_le : C * ((t : ℝ) - (s : ℝ)) ^ b ≤
          C * ((t : ℝ) - (s : ℝ)) ^ a :=
        mul_le_mul_of_nonneg_left hpow_le hCpos.le
      exact le_trans hb hmul_le

private lemma pieceHolder_of_cell_good (f : DLoc) {a : ℝ} (ha0 : 0 < a)
    {N n0 : ℕ} (hNpos : 1 ≤ N)
    (hgood : ∀ n ≥ n0, ∀ i < 2 ^ n, CellGood a N n i f) :
    PieceHolder (DLoc.restrict 1 f) a := by
  classical
  let g : D 1 ℝ := DLoc.restrict 1 f
  obtain ⟨M, hM⟩ := Metric.isBounded_range_iff.mp (isBounded_range g)
  have hMnonneg : 0 ≤ M := by
    have h := hM (⟨(0 : ℝ), le_rfl, by norm_num⟩ : I) (⟨(0 : ℝ), le_rfl, by norm_num⟩ : I)
    simpa using h
  let Ch : ℝ := max (4 * (N : ℝ) * (2 : ℝ) ^ a) (M * (2 : ℝ) ^ ((n0 : ℝ) * a))
  have hCh_nonneg : 0 ≤ Ch := by
    refine le_trans ?_ (le_max_left _ _)
    positivity
  have hCh_small : 4 * (N : ℝ) * (2 : ℝ) ^ a ≤ Ch := le_max_left _ _
  have hCh_large : M * (2 : ℝ) ^ ((n0 : ℝ) * a) ≤ Ch := le_max_right _ _
  have hNpos_real : 0 < N := by omega
  refine ⟨2 * N + 1, Ch, ?_⟩
  intro s t hst
  let L : ℝ := (t : ℝ) - (s : ℝ)
  have hL_nonneg : 0 ≤ L := by
    have : (s : ℝ) ≤ (t : ℝ) := by exact_mod_cast hst
    dsimp [L]
    linarith
  have hL_le_one : L ≤ 1 := by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := s.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    dsimp [L]
    linarith
  by_cases hL0 : L = 0
  · have hst_eq : s = t := by
      apply Subtype.ext
      dsimp [L] at hL0
      linarith
    refine ⟨∅, by simp, ?_⟩
    intro u v hsu huv hvt _
    have huv_eq : u = v := by
      apply le_antisymm huv
      calc
        v ≤ t := hvt
        _ = s := hst_eq.symm
        _ ≤ u := hsu
    rw [huv_eq]
    have hbound_zero : Ch * ((t : ℝ) - (s : ℝ)) ^ a = 0 := by
      have hts : (t : ℝ) - (s : ℝ) = 0 := by
        have : (s : ℝ) = (t : ℝ) := congrArg Subtype.val hst_eq
        linarith
      rw [hts, Real.zero_rpow ha0.ne', mul_zero]
    rw [hbound_zero]
    simp
  · have hLpos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hL0)
    by_cases hsmall : L ≤ (pieceCellLen n0 : ℝ)
    · obtain ⟨n, hLlow, hLhigh⟩ := exists_dyadic_level hLpos hL_le_one
      have hn0 : n0 ≤ n := by
        by_contra hlt
        have hnlt : n < n0 := Nat.lt_of_not_ge hlt
        have hexp_le : ((n + 1 : ℕ) : ℝ) ≤ (n0 : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hnlt
        have hle_exp : -(n0 : ℝ) ≤ -((n + 1 : ℕ) : ℝ) := by linarith
        have hmono : (2 : ℝ) ^ (-(n0 : ℝ)) ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hle_exp
        have hsmall' : L ≤ (2 : ℝ) ^ (-(n0 : ℝ)) := by
          rw [← pieceCellLen_coe n0]
          exact hsmall
        linarith
      let τn : ℝ≥0 := pieceCellLen n
      have hτpos : 0 < (τn : ℝ) := pieceCellLen_pos n
      have hs_lt_one : (s : ℝ) < 1 := by
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        dsimp [L] at hLpos
        linarith
      let i0 : ℕ := Nat.floor ((s : ℝ) / (τn : ℝ))
      have hfloor_le : (i0 : ℝ) ≤ (s : ℝ) / (τn : ℝ) :=
        Nat.floor_le (div_nonneg s.2.1 hτpos.le)
      have hfloor_lt : (s : ℝ) / (τn : ℝ) < (i0 : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hdiv_lt : (s : ℝ) / (τn : ℝ) < (2 : ℝ) ^ n := by
        calc
          (s : ℝ) / (τn : ℝ) < 1 / (τn : ℝ) :=
            div_lt_div_of_pos_right hs_lt_one hτpos
          _ = ((τn : ℝ))⁻¹ := by rw [one_div]
          _ = (2 : ℝ) ^ n := by
            dsimp [τn]
            exact pieceCellLen_inv n
      have hi0_lt : i0 < 2 ^ n := by
        have hreal : (i0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
          calc
            (i0 : ℝ) ≤ (s : ℝ) / (τn : ℝ) := hfloor_le
            _ < (2 : ℝ) ^ n := hdiv_lt
            _ = ((2 ^ n : ℕ) : ℝ) := (nnatCast_pow_two n).symm
        exact_mod_cast hreal
      have hs0_le_s : (pieceGridStart n i0 : ℝ) ≤ (s : ℝ) := by
        have h : (i0 : ℝ) * (pieceCellLen n : ℝ) ≤ (s : ℝ) :=
          (le_div_iff₀ hτpos).mp hfloor_le
        change (i0 : ℝ) * (pieceCellLen n : ℝ) ≤ (s : ℝ)
        exact h
      have hs_lt_b : (s : ℝ) < (pieceGridStart n (i0 + 1) : ℝ) := by
        have h : (s : ℝ) < ((i0 : ℝ) + 1) * (pieceCellLen n : ℝ) :=
          (div_lt_iff₀ hτpos).mp hfloor_lt
        have hcast : ((i0 + 1 : ℕ) : ℝ) = (i0 : ℝ) + 1 := by push_cast; ring
        have hgrid : (pieceGridStart n (i0 + 1) : ℝ) =
            ((i0 : ℝ) + 1) * (pieceCellLen n : ℝ) := by
          change ((i0 + 1 : ℕ) : ℝ) * (pieceCellLen n : ℝ) =
            ((i0 : ℝ) + 1) * (pieceCellLen n : ℝ)
          rw [hcast]
        rw [hgrid]
        exact h
      let bI : I :=
        ⟨(pieceGridStart n (i0 + 1) : ℝ), (pieceGridStart n (i0 + 1)).coe_nonneg, by
          change ((i0 + 1 : ℕ) : ℝ) * (pieceCellLen n : ℝ) ≤ 1
          have hle : ((i0 + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n := by
            have hnat : i0 + 1 ≤ 2 ^ n := Nat.succ_le_of_lt hi0_lt
            rw [← nnatCast_pow_two n]
            exact_mod_cast hnat
          calc
            ((i0 + 1 : ℕ) : ℝ) * (pieceCellLen n : ℝ)
                ≤ (2 : ℝ) ^ n * (pieceCellLen n : ℝ) :=
                  mul_le_mul_of_nonneg_right hle (pieceCellLen_pos n).le
            _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ)) := by
                  rw [pieceCellLen_coe, Real.rpow_natCast]
            _ = 1 := by
                  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                  simp⟩
      have hgood0 : CellGood a N n i0 f := hgood n hn0 i0 hi0_lt
      have hsτ0 : (pieceGridStart n i0 : ℝ) + (pieceCellLen n : ℝ) ≤ 1 := by
        change ((pieceGridStart n i0 + pieceCellLen n : ℝ≥0) : ℝ) ≤ 1
        rw [pieceCellLen_add_eq_grid n i0]
        exact bI.2.2
      obtain ⟨J0, hJ0card, hJ0⟩ := hasPieces_cell f hsτ0 hgood0.1 hgood0.2
      by_cases h1 : i0 + 1 < 2 ^ n
      · have hgood1 : CellGood a N n (i0 + 1) f := hgood n hn0 (i0 + 1) h1
        have hsτ1 := pieceGridStart_add_cellLen_le n (i0 + 1) h1
        obtain ⟨J1, hJ1card, hJ1⟩ := hasPieces_cell f hsτ1 hgood1.1 hgood1.2
        let J : Finset I := J0 ∪ J1 ∪ {bI}
        have hJcard : J.card ≤ 2 * N + 1 := by
          have h1le : (J0 ∪ J1).card ≤ J0.card + J1.card := Finset.card_union_le _ _
          have h2le : (J0 ∪ J1 ∪ {bI}).card ≤ (J0 ∪ J1).card + ({bI} : Finset I).card :=
            Finset.card_union_le _ _
          simp only [Finset.card_singleton] at h2le
          change J.card ≤ 2 * N + 1
          dsimp [J]
          omega
        refine ⟨J, hJcard, ?_⟩
        intro u v hsu huv hvt hsep
        have hcases : v < bI ∨ bI ≤ u := by
          by_cases hb : bI ≤ u
          · exact Or.inr hb
          · left
            have hu_lt_b : u < bI := lt_of_not_ge hb
            by_contra hvnot
            have hb_le_v : bI ≤ v := le_of_not_gt hvnot
            have hmem_b : bI ∈ J := by
              change bI ∈ J0 ∪ J1 ∪ {bI}
              simp
            exact hsep bI hmem_b ⟨hu_lt_b, hb_le_v⟩
        have hLτ : L ≤ (pieceCellLen n : ℝ) := by rw [pieceCellLen_coe]; exact hLhigh
        have hcell_bound : 2 * (2 * (N : ℝ) * (pieceκ a n)⁻¹) ≤
            Ch * ((t : ℝ) - (s : ℝ)) ^ a := by
          have h := cell_oscillation_le ha0 hNpos_real hLpos hLlow hCh_small
          have hL_eq : L = (t : ℝ) - (s : ℝ) := rfl
          rw [← hL_eq]
          calc
            2 * (2 * (N : ℝ) * (pieceκ a n)⁻¹) = 4 * (N : ℝ) * (pieceκ a n)⁻¹ := by ring
            _ ≤ Ch * L ^ a := h
        rcases hcases with hv_b | hb_u
        · have hsep0 : ∀ j ∈ J0, ¬ (u < j ∧ j ≤ v) := by
            intro j hj
            exact hsep j (by change j ∈ J0 ∪ J1 ∪ {bI}; simp [hj])
          have hs0u : (⟨(pieceGridStart n i0 : ℝ), (pieceGridStart n i0).coe_nonneg,
              by linarith [s.2.1, s.2.2, hs0_le_s]⟩ : I) ≤ u := by
            change (pieceGridStart n i0 : ℝ) ≤ (u : ℝ)
            have : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hsu
            linarith
          have hvt0 : v ≤ (⟨((pieceGridStart n i0 + pieceCellLen n : ℝ≥0) : ℝ),
              by positivity, hsτ0⟩ : I) := by
            change (v : ℝ) ≤ ((pieceGridStart n i0 + pieceCellLen n : ℝ≥0) : ℝ)
            rw [pieceCellLen_add_eq_grid n i0]
            have : (v : ℝ) < (bI : ℝ) := by exact_mod_cast hv_b
            change (v : ℝ) < (pieceGridStart n (i0 + 1) : ℝ) at this
            linarith
          have h0 := hJ0 u v hs0u huv hvt0 hsep0
          exact le_trans h0 hcell_bound
        · have hsep1 : ∀ j ∈ J1, ¬ (u < j ∧ j ≤ v) := by
            intro j hj
            exact hsep j (by change j ∈ J0 ∪ J1 ∪ {bI}; simp [hj])
          have hs1_le1 : (pieceGridStart n (i0 + 1) : ℝ) ≤ 1 := by
            have h := hsτ1
            simp only [NNReal.coe_add] at h
            linarith [(pieceCellLen n).coe_nonneg]
          have hs1u : (⟨(pieceGridStart n (i0 + 1) : ℝ),
              (pieceGridStart n (i0 + 1)).coe_nonneg, hs1_le1⟩ : I) ≤ u := by
            change (pieceGridStart n (i0 + 1) : ℝ) ≤ (u : ℝ)
            have : (bI : ℝ) ≤ (u : ℝ) := by exact_mod_cast hb_u
            change (pieceGridStart n (i0 + 1) : ℝ) ≤ (u : ℝ) at this
            exact this
          have hvt1 : v ≤ (⟨((pieceGridStart n (i0 + 1) + pieceCellLen n : ℝ≥0) : ℝ),
              by positivity, hsτ1⟩ : I) := by
            change (v : ℝ) ≤ ((pieceGridStart n (i0 + 1) + pieceCellLen n : ℝ≥0) : ℝ)
            have hsum : ((pieceGridStart n (i0 + 1) + pieceCellLen n : ℝ≥0) : ℝ) =
                (pieceGridStart n (i0 + 1) : ℝ) + (pieceCellLen n : ℝ) := by
              simp [NNReal.coe_add]
            rw [hsum]
            have hvtR : (v : ℝ) ≤ (t : ℝ) := by exact_mod_cast hvt
            have hsb : (s : ℝ) < (pieceGridStart n (i0 + 1) : ℝ) := hs_lt_b
            dsimp [L] at hLτ
            linarith
          have h1b := hJ1 u v hs1u huv hvt1 hsep1
          exact le_trans h1b hcell_bound
      · let J : Finset I := J0 ∪ {bI}
        have hJcard : J.card ≤ 2 * N + 1 := by
          have hle : J.card ≤ J0.card + ({bI} : Finset I).card := Finset.card_union_le _ _
          simp only [Finset.card_singleton] at hle
          change J.card ≤ 2 * N + 1
          omega
        refine ⟨J, hJcard, ?_⟩
        intro u v hsu huv hvt hsep
        have hcases : v < bI ∨ bI ≤ u := by
          by_cases hb : bI ≤ u
          · exact Or.inr hb
          · left
            have hu_lt_b : u < bI := lt_of_not_ge hb
            by_contra hvnot
            have hb_le_v : bI ≤ v := le_of_not_gt hvnot
            have hmem_b : bI ∈ J := by
              change bI ∈ J0 ∪ {bI}
              simp
            exact hsep bI hmem_b ⟨hu_lt_b, hb_le_v⟩
        have hcell_bound : 2 * (2 * (N : ℝ) * (pieceκ a n)⁻¹) ≤
            Ch * ((t : ℝ) - (s : ℝ)) ^ a := by
          have h := cell_oscillation_le ha0 hNpos_real hLpos hLlow hCh_small
          have hL_eq : L = (t : ℝ) - (s : ℝ) := rfl
          rw [← hL_eq]
          calc
            2 * (2 * (N : ℝ) * (pieceκ a n)⁻¹) = 4 * (N : ℝ) * (pieceκ a n)⁻¹ := by ring
            _ ≤ Ch * L ^ a := h
        rcases hcases with hv_b | hb_u
        · have hsep0 : ∀ j ∈ J0, ¬ (u < j ∧ j ≤ v) := by
            intro j hj
            exact hsep j (by change j ∈ J0 ∪ {bI}; simp [hj])
          have hs0u : (⟨(pieceGridStart n i0 : ℝ), (pieceGridStart n i0).coe_nonneg,
              by linarith [s.2.1, s.2.2, hs0_le_s]⟩ : I) ≤ u := by
            change (pieceGridStart n i0 : ℝ) ≤ (u : ℝ)
            have : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hsu
            linarith
          have hvt0 : v ≤ (⟨((pieceGridStart n i0 + pieceCellLen n : ℝ≥0) : ℝ),
              by positivity, hsτ0⟩ : I) := by
            change (v : ℝ) ≤ ((pieceGridStart n i0 + pieceCellLen n : ℝ≥0) : ℝ)
            rw [pieceCellLen_add_eq_grid n i0]
            have : (v : ℝ) < (bI : ℝ) := by exact_mod_cast hv_b
            change (v : ℝ) < (pieceGridStart n (i0 + 1) : ℝ) at this
            linarith
          have h0 := hJ0 u v hs0u huv hvt0 hsep0
          exact le_trans h0 hcell_bound
        · have hi0_eq : i0 + 1 = 2 ^ n := by
            have hle : i0 + 1 ≤ 2 ^ n := Nat.succ_le_of_lt hi0_lt
            omega
          have hbI_one : (bI : ℝ) = 1 := by
            change (pieceGridStart n (i0 + 1) : ℝ) = 1
            change ((i0 + 1 : ℕ) : ℝ) * (pieceCellLen n : ℝ) = 1
            rw [hi0_eq, nnatCast_pow_two n, pieceCellLen_coe,
              ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
            simp
          have huv_eq : u = v := by
            apply Subtype.ext
            have hb_le_u : (bI : ℝ) ≤ (u : ℝ) := by exact_mod_cast hb_u
            have hu_le1 : (u : ℝ) ≤ 1 := u.2.2
            have hv_le1 : (v : ℝ) ≤ 1 := v.2.2
            have huvR : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
            rw [hbI_one] at hb_le_u
            linarith
          rw [huv_eq]
          have hRHS_nonneg : 0 ≤ Ch * ((t : ℝ) - (s : ℝ)) ^ a :=
            mul_nonneg hCh_nonneg (Real.rpow_nonneg hL_nonneg a)
          simpa using hRHS_nonneg
    · have hLbig : (2 : ℝ) ^ (-(n0 : ℝ)) < L := by
        have h := lt_of_not_ge hsmall
        rwa [pieceCellLen_coe] at h
      refine ⟨∅, by simp, ?_⟩
      intro u v hsu huv hvt _
      have hdiff : |g v - g u| ≤ M := by
        have hdist := hM u v
        rw [Real.dist_eq] at hdist
        simpa only [abs_sub_comm] using hdist
      exact le_trans hdiff (large_interval_bound ha0 hMnonneg hLbig hCh_large)

private theorem ae_pieceHolder_fixed (hT : T.Admissible) (hX : IsLevyProcess T X P)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a * upperIndex T.psi < 1) :
    ∀ᵐ ω ∂P, PieceHolder (DLoc.restrict 1 (X ω)) a := by
  filter_upwards [ae_eventually_cell_good hT hX ha0 ha1] with ω hω
  obtain ⟨N, n0, hNpos, hgood⟩ := hω
  exact pieceHolder_of_cell_good (X ω) ha0 hNpos hgood

/-- Almost surely, for every `0 < a < 1 / η`, the Lévy process on `[0,1]` varies by at most `C |t - s|^a` on `[s,t]` outside
a bounded number of times. -/
theorem IsLevyProcess.ae_pieceHolder (hT : T.Admissible) (hX : IsLevyProcess T X P) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, 0 < a → a * upperIndex T.psi < 1 → PieceHolder (DLoc.restrict 1 (X ω)) a := by
  classical
  have hae_rat : ∀ᵐ ω ∂P,
      ∀ q : {q : ℚ // 0 < (q : ℝ) ∧ (q : ℝ) * upperIndex T.psi < 1},
        PieceHolder (DLoc.restrict 1 (X ω)) (q.1 : ℝ) := by
    rw [ae_all_iff]
    intro q
    exact ae_pieceHolder_fixed hT hX q.2.1 q.2.2
  filter_upwards [hae_rat] with ω hω
  intro a ha0 ha1
  obtain ⟨q, hqη⟩ : ∃ q : ℚ, a < (q : ℝ) ∧ (q : ℝ) * upperIndex T.psi < 1 := by
    by_cases hη : 0 < upperIndex T.psi
    · have ha_lt : a < 1 / upperIndex T.psi := by
        rw [lt_div_iff₀ hη]
        linarith
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn ha_lt
      refine ⟨q, hq1, ?_⟩
      have h := mul_lt_mul_of_pos_right hq2 hη
      rwa [one_div_mul_cancel hη.ne'] at h
    · have hηle : upperIndex T.psi ≤ 0 := le_of_not_gt hη
      obtain ⟨q, hq1, _hq2⟩ := exists_rat_btwn (show a < a + 1 by linarith)
      refine ⟨q, hq1, ?_⟩
      have hmul : (q : ℝ) * upperIndex T.psi ≤ a * upperIndex T.psi := by
        calc
          (q : ℝ) * upperIndex T.psi
              = a * upperIndex T.psi + ((q : ℝ) - a) * upperIndex T.psi := by ring
          _ ≤ a * upperIndex T.psi + 0 := by
                linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq1.le) hηle]
          _ = a * upperIndex T.psi := by ring
      linarith
  have hqpos : 0 < (q : ℝ) := lt_trans ha0 hqη.1
  have hPiece : PieceHolder (DLoc.restrict 1 (X ω)) (q : ℝ) :=
    hω ⟨q, hqpos, hqη.2⟩
  exact PieceHolder.mono_exponent ha0 hqη.1.le hPiece

end LevyMaps
