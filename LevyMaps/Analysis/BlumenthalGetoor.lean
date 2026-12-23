module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Tactic.Linarith

/-!
# Analytic Blumenthal–Getoor indices

These are the exact lower/upper growth-index definitions of
Section 1.2 of the paper, and their evaluation on pure powers. They are
indices of a real function. The supremum/infimum definitions are
used on nonempty bounded sets in the proved pure-power characterizations.
-/

@[expose] public section

namespace LevyMaps.BlumenthalGetoor

open Filter Set
open scoped Topology

/-- Nonnegative exponents for which the rescaled function diverges to infinity. -/
def lowerExponents (psi : ℝ → ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ Tendsto (fun x : ℝ => x ^ (-c) * psi x) atTop atTop}

/-- Nonnegative exponents for which the rescaled function tends to zero. -/
def upperExponents (psi : ℝ → ℝ) : Set ℝ :=
  {c | 0 ≤ c ∧ Tendsto (fun x : ℝ => x ^ (-c) * psi x) atTop (𝓝 0)}

noncomputable def lowerIndex (psi : ℝ → ℝ) : ℝ := sSup (lowerExponents psi)
noncomputable def upperIndex (psi : ℝ → ℝ) : ℝ := sInf (upperExponents psi)

/-- The normalization in the paper subtracts exponents at positive parameters. -/
theorem normalized_power {x : ℝ} (hx : 0 < x) (a c : ℝ) :
    x ^ (-c) * x ^ a = x ^ (a - c) := by
  rw [← Real.rpow_add hx]
  congr 1
  linarith

theorem lowerExponents_power {a : ℝ} (_ha : 0 < a) :
    lowerExponents (fun x : ℝ => x ^ a) = Ico 0 a := by
  ext c
  constructor
  · rintro ⟨hc, hlim⟩
    refine ⟨hc, ?_⟩
    by_contra hca
    have hca' : a - c ≤ 0 := by linarith
    have hlarge := hlim.eventually (eventually_gt_atTop (1 : ℝ))
    obtain ⟨x, hx, hlarge⟩ := ((eventually_ge_atTop (1 : ℝ)).and hlarge).exists
    rw [normalized_power (by linarith) a c] at hlarge
    have hbound := Real.rpow_le_one_of_one_le_of_nonpos hx hca'
    linarith
  · rintro ⟨hc, hca⟩
    refine ⟨hc, ?_⟩
    apply (tendsto_rpow_atTop (sub_pos.mpr hca)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (normalized_power hx a c).symm

theorem upperExponents_power {a : ℝ} (ha : 0 < a) :
    upperExponents (fun x : ℝ => x ^ a) = Ioi a := by
  ext c
  constructor
  · rintro ⟨hc, hlim⟩
    change a < c
    by_contra hca
    have hca' : 0 ≤ a - c := by linarith
    have hsmall := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))
    obtain ⟨x, hx, hsmall⟩ := ((eventually_ge_atTop (1 : ℝ)).and hsmall).exists
    rw [normalized_power (by linarith) a c] at hsmall
    have hbound := Real.one_le_rpow hx hca'
    linarith
  · intro hca
    refine ⟨le_of_lt (ha.trans hca), ?_⟩
    have hlim := tendsto_rpow_neg_atTop (sub_pos.mpr hca)
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [normalized_power hx a c]
    congr 1
    linarith

/-- The lower analytic index of a positive pure power is its exponent. -/
theorem lowerIndex_power {a : ℝ} (ha : 0 < a) :
    lowerIndex (fun x : ℝ => x ^ a) = a := by
  rw [lowerIndex, lowerExponents_power ha, csSup_Ico ha]

/-- The upper analytic index of a positive pure power is its exponent. -/
theorem upperIndex_power {a : ℝ} (ha : 0 < a) :
    upperIndex (fun x : ℝ => x ^ a) = a := by
  rw [upperIndex, upperExponents_power ha, csInf_Ioi]

end LevyMaps.BlumenthalGetoor
