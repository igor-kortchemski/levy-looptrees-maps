module

public import LevyMaps.Geometry.CodedMetricMeasure
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Topology.Algebra.Affine
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The continuous height-coding pseudometric

For a continuous height on the genuine unit interval, define the minimum
height between two parameters and the usual tree-coding distance. This is the
continuous-height part of the construction in Section 2.2 of the paper; nothing is
said here about càdlàg paths or random processes.

The moving-interval minimum is continuous because affine interpolation
parametrizes each closed interval by the same compact unit interval. We prove
that parametrization's image equality before using the compact-minimum API.
-/

@[expose] public section

namespace LevyMaps.TreeCoding

open scoped unitInterval
open Set

/-- Minimum of a continuous height over the closed interval between two parameters. -/
noncomputable def intervalMinimum (h : C(I, ℝ)) (s t : I) : ℝ :=
  sInf (h '' uIcc s t)

/-- The coding distance; the height need not be nonnegative or rooted. -/
noncomputable def treeDist (h : C(I, ℝ)) (s t : I) : ℝ :=
  h s + h t - 2 * intervalMinimum h s t

/-- Compactness ensures that the infimum is a genuine attained minimum. -/
theorem intervalMinimum_attained (h : C(I, ℝ)) (s t : I) :
    ∃ x ∈ uIcc s t, intervalMinimum h s t = h x :=
  (isCompact_uIcc : IsCompact (uIcc s t)).exists_sInf_image_eq nonempty_uIcc
    h.continuous.continuousOn

theorem intervalMinimum_le (h : C(I, ℝ)) {s t x : I} (hx : x ∈ uIcc s t) :
    intervalMinimum h s t ≤ h x := by
  apply csInf_le
  · exact (isCompact_uIcc : IsCompact (uIcc s t)).bddBelow_image h.continuous.continuousOn
  · exact mem_image_of_mem h hx

theorem intervalMinimum_le_left (h : C(I, ℝ)) (s t : I) :
    intervalMinimum h s t ≤ h s := intervalMinimum_le h left_mem_uIcc

theorem intervalMinimum_le_right (h : C(I, ℝ)) (s t : I) :
    intervalMinimum h s t ≤ h t := intervalMinimum_le h right_mem_uIcc

@[simp]
theorem intervalMinimum_self (h : C(I, ℝ)) (s : I) : intervalMinimum h s s = h s := by
  simp [intervalMinimum]

theorem intervalMinimum_comm (h : C(I, ℝ)) (s t : I) :
    intervalMinimum h s t = intervalMinimum h t s := by
  rw [intervalMinimum, intervalMinimum, uIcc_comm s t]

/-- The minimum on the outer interval is bounded below by one of the adjacent minima. -/
theorem min_intervalMinimum_le (h : C(I, ℝ)) (s t u : I) :
    min (intervalMinimum h s t) (intervalMinimum h t u) ≤ intervalMinimum h s u := by
  obtain ⟨x, hx, hmin⟩ := intervalMinimum_attained h s u
  rw [hmin]
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hx with hst | htu
  · exact (min_le_left _ _).trans (intervalMinimum_le h hst)
  · exact (min_le_right _ _).trans (intervalMinimum_le h htu)

@[simp]
theorem treeDist_self (h : C(I, ℝ)) (s : I) : treeDist h s s = 0 := by
  simp only [treeDist, intervalMinimum_self]
  ring

theorem treeDist_comm (h : C(I, ℝ)) (s t : I) : treeDist h s t = treeDist h t s := by
  rw [treeDist, treeDist, intervalMinimum_comm h s t]
  ring

theorem treeDist_nonneg (h : C(I, ℝ)) (s t : I) : 0 ≤ treeDist h s t := by
  have hs := intervalMinimum_le_left h s t
  have ht := intervalMinimum_le_right h s t
  dsimp [treeDist]
  linarith

/-- The usual coding formula is a pseudometric on the parameter interval. -/
theorem treeDist_triangle (h : C(I, ℝ)) (s t u : I) :
    treeDist h s u ≤ treeDist h s t + treeDist h t u := by
  have hmin := min_intervalMinimum_le h s t u
  have hst := intervalMinimum_le_right h s t
  have htu := intervalMinimum_le_left h t u
  dsimp [treeDist]
  rcases le_total (intervalMinimum h s t) (intervalMinimum h t u) with hle | hle
  · rw [min_eq_left hle] at hmin
    linarith
  · rw [min_eq_right hle] at hmin
    linarith

/-- Two parameters are identified exactly when both heights equal their common minimum. -/
theorem treeDist_eq_zero_iff (h : C(I, ℝ)) (s t : I) :
    treeDist h s t = 0 ↔ h s = intervalMinimum h s t ∧ h t = intervalMinimum h s t := by
  have hs := intervalMinimum_le_left h s t
  have ht := intervalMinimum_le_right h s t
  dsimp [treeDist]
  constructor
  · intro hd
    constructor <;> linarith
  · rintro ⟨hs, ht⟩
    rw [hs, ht]
    ring

/-- Affine interpolation stays inside the unit interval. -/
noncomputable def interpolate (s t u : I) : I :=
  ⟨AffineMap.lineMap (s : ℝ) (t : ℝ) (u : ℝ),
    (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).segment_subset s.property t.property
      (lineMap_mem_segment ℝ (s : ℝ) (t : ℝ) u.property)⟩

theorem mem_uIcc_coe_iff {s t x : I} :
    x ∈ uIcc s t ↔ (x : ℝ) ∈ uIcc (s : ℝ) (t : ℝ) := by
  rw [mem_uIcc, mem_uIcc]
  rfl

/-- The fixed interpolation parameter covers precisely the moving closed interval. -/
theorem range_interpolate (s t : I) : range (interpolate s t) = uIcc s t := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    rw [mem_uIcc_coe_iff]
    have hu := lineMap_mem_segment ℝ (s : ℝ) (t : ℝ) u.property
    simpa only [interpolate, segment_eq_uIcc] using hu
  · intro hx
    have hx' : (x : ℝ) ∈ segment ℝ (s : ℝ) (t : ℝ) := by
      rw [segment_eq_uIcc]
      exact mem_uIcc_coe_iff.mp hx
    rw [segment_eq_image_lineMap] at hx'
    obtain ⟨u, hu, hueq⟩ := hx'
    exact ⟨⟨u, hu⟩, Subtype.ext hueq⟩

/-- Interpolation is continuous in both endpoints and its parameter. -/
theorem continuous_interpolate :
    Continuous (fun p : (I × I) × I => interpolate p.1.1 p.1.2 p.2) := by
  unfold interpolate
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).lineMap
    (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))
    (continuous_subtype_val.comp continuous_snd)

/-- The image equality justifies replacing the moving interval by a fixed compact set. -/
theorem interpolation_height_image (h : C(I, ℝ)) (s t : I) :
    (fun u : I => h (interpolate s t u)) '' (univ : Set I) = h '' uIcc s t := by
  rw [image_univ, range_comp', range_interpolate]

/-- Minimum height depends jointly continuously on both endpoints. -/
theorem continuous_intervalMinimum (h : C(I, ℝ)) :
    Continuous (fun p : I × I => intervalMinimum h p.1 p.2) := by
  have hk : Continuous (fun p : (I × I) × I => h (interpolate p.1.1 p.1.2 p.2)) :=
    h.continuous.comp continuous_interpolate
  have hc : Continuous (fun p : I × I =>
      sInf ((fun u : I => h (interpolate p.1 p.2 u)) '' (univ : Set I))) :=
    (isCompact_univ : IsCompact (univ : Set I)).continuous_sInf hk
  simpa only [intervalMinimum, interpolation_height_image] using hc

/-- Joint continuity is in the original Euclidean coding topology. -/
theorem continuous_treeDist (h : C(I, ℝ)) :
    Continuous (fun p : I × I => treeDist h p.1 p.2) :=
  ((h.continuous.comp continuous_fst).add (h.continuous.comp continuous_snd)).sub
    (continuous_const.mul (continuous_intervalMinimum h))

/-- The checked continuous-height formula supplies the generic metric/volume quotient API. -/
noncomputable def continuousPseudometric (h : C(I, ℝ)) :
    CodedMetricMeasure.ContinuousPseudometric I where
  distance := treeDist h
  self := treeDist_self h
  comm := treeDist_comm h
  triangle := treeDist_triangle h
  continuous_distance := continuous_treeDist h

end LevyMaps.TreeCoding
