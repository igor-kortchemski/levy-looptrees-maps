module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith

/-!
# Cycle distance

The cycle of length `ℓ` in Section 2.2 of the paper is the interval
`[0, ℓ]` with its endpoints identified, with distance
`min |x - y| (ℓ - |x - y|)`. The formula is a pseudometric on the interval;
its separation quotient identifies exactly the endpoints. Length zero is
handled directly, without identifying it with `AddCircle 0`.
-/

@[expose] public section

namespace LevyMaps.CycleDistance

/-- The cycle-distance formula; metric properties require coordinates in `[0, ℓ]`. -/
def cycleDist (ℓ x y : ℝ) : ℝ := min |x - y| (ℓ - |x - y|)

theorem cycleDist_comm (ℓ x y : ℝ) : cycleDist ℓ x y = cycleDist ℓ y x := by
  simp only [cycleDist, abs_sub_comm x y]

@[simp]
theorem cycleDist_self {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (x : ℝ) : cycleDist ℓ x x = 0 := by
  simp [cycleDist, min_eq_left hℓ]

theorem cycleDist_le_abs (ℓ x y : ℝ) : cycleDist ℓ x y ≤ |x - y| :=
  min_le_left _ _

theorem cycleDist_le_complement (ℓ x y : ℝ) :
    cycleDist ℓ x y ≤ ℓ - |x - y| := min_le_right _ _

/-- The difference of two interval coordinates cannot exceed its length. -/
theorem abs_sub_le_length {ℓ x y : ℝ} (hx : x ∈ Set.Icc 0 ℓ)
    (hy : y ∈ Set.Icc 0 ℓ) : |x - y| ≤ ℓ := by
  rw [abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem cycleDist_nonneg {ℓ x y : ℝ} (hx : x ∈ Set.Icc 0 ℓ)
    (hy : y ∈ Set.Icc 0 ℓ) : 0 ≤ cycleDist ℓ x y :=
  le_min (abs_nonneg _) (sub_nonneg.mpr (abs_sub_le_length hx hy))

theorem cycleDist_le_half (ℓ x y : ℝ) : cycleDist ℓ x y ≤ ℓ / 2 := by
  have h₁ := cycleDist_le_abs ℓ x y
  have h₂ := cycleDist_le_complement ℓ x y
  linarith

/-- Three points in an interval have total pairwise distance at most twice its length. -/
theorem perimeter_le {ℓ x y z : ℝ} (hx : x ∈ Set.Icc 0 ℓ)
    (hy : y ∈ Set.Icc 0 ℓ) (hz : z ∈ Set.Icc 0 ℓ) :
    |x - y| + |y - z| + |x - z| ≤ 2 * ℓ := by
  rcases le_total 0 (x - y) with hxy | hxy <;>
    rcases le_total 0 (y - z) with hyz | hyz <;>
    rcases le_total 0 (x - z) with hxz | hxz <;>
    simp only [abs_of_nonneg, abs_of_nonpos, *] <;>
    linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2]

/-- The short-arc distance satisfies the triangle inequality on the closed interval. -/
theorem cycleDist_triangle {ℓ x y z : ℝ} (hx : x ∈ Set.Icc 0 ℓ)
    (hy : y ∈ Set.Icc 0 ℓ) (hz : z ∈ Set.Icc 0 ℓ) :
    cycleDist ℓ x z ≤ cycleDist ℓ x y + cycleDist ℓ y z := by
  have hxy := abs_sub_le x z y
  have hyz := abs_sub_le y x z
  have hxz := abs_sub_le x y z
  have hp := perimeter_le hx hy hz
  rw [cycleDist, cycleDist, cycleDist, min_add, add_min, add_min]
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · exact (min_le_left _ _).trans hxz
  · have h := min_le_right |x - z| (ℓ - |x - z|)
    rw [abs_sub_comm y x] at hyz
    linarith
  · have h := min_le_right |x - z| (ℓ - |x - z|)
    rw [abs_sub_comm z y] at hxy
    linarith
  · have h := min_le_left |x - z| (ℓ - |x - z|)
    linarith

/-- Only equal coordinates or the two endpoints have zero cycle distance. -/
theorem cycleDist_eq_zero_iff {ℓ x y : ℝ} (hx : x ∈ Set.Icc 0 ℓ)
    (hy : y ∈ Set.Icc 0 ℓ) :
    cycleDist ℓ x y = 0 ↔ x = y ∨ (x = 0 ∧ y = ℓ) ∨ (x = ℓ ∧ y = 0) := by
  constructor
  · intro h
    have hmin : |x - y| = 0 ∨ ℓ - |x - y| = 0 := by
      by_cases hle : |x - y| ≤ ℓ - |x - y|
      · exact Or.inl (by simpa only [cycleDist, min_eq_left hle] using h)
      · exact Or.inr (by simpa only [cycleDist, min_eq_right (le_of_not_ge hle)] using h)
    rcases hmin with h | h
    · exact Or.inl (sub_eq_zero.mp (abs_eq_zero.mp h))
    · rcases le_total 0 (x - y) with hsign | hsign
      · rw [abs_of_nonneg hsign] at h
        exact Or.inr (Or.inr ⟨by linarith [hx.2, hy.1], by linarith [hx.2, hy.1]⟩)
      · rw [abs_of_nonpos hsign] at h
        exact Or.inr (Or.inl ⟨by linarith [hx.1, hy.2], by linarith [hx.1, hy.2]⟩)
  · intro h
    have hℓ : 0 ≤ ℓ := hx.1.trans hx.2
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [cycleDist, abs_of_nonneg hℓ, min_eq_left hℓ, min_eq_right hℓ]

/-- Nonnegative scaling of the length and both coordinates scales distance. -/
theorem cycleDist_mul {c : ℝ} (hc : 0 ≤ c) (ℓ x y : ℝ) :
    cycleDist (c * ℓ) (c * x) (c * y) = c * cycleDist ℓ x y := by
  simp only [cycleDist, ← mul_sub, abs_mul, abs_of_nonneg hc,
    ← mul_min_of_nonneg _ _ hc]

@[simp]
theorem cycleDist_zero_length {x y : ℝ} (hx : x ∈ Set.Icc 0 0)
    (hy : y ∈ Set.Icc 0 0) : cycleDist 0 x y = 0 := by
  have hx0 : x = 0 := le_antisymm hx.2 hx.1
  have hy0 : y = 0 := le_antisymm hy.2 hy.1
  simp [hx0, hy0]

@[simp]
theorem cycleDist_endpoints {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : cycleDist ℓ 0 ℓ = 0 := by
  simp [cycleDist, abs_of_nonneg hℓ, hℓ]

/-- The formula is jointly continuous in its two coordinates. -/
theorem continuous_cycleDist (ℓ : ℝ) :
    Continuous (fun p : ℝ × ℝ => cycleDist ℓ p.1 p.2) :=
  (continuous_fst.sub continuous_snd).abs.min
    (continuous_const.sub (continuous_fst.sub continuous_snd).abs)

/-- A separate carrier so that the interval's Euclidean metric is not inherited. -/
@[ext]
structure Point (ℓ : ℝ) where
  val : ℝ
  val_mem : val ∈ Set.Icc 0 ℓ

noncomputable instance instPseudoMetricSpacePoint (ℓ : ℝ) : PseudoMetricSpace (Point ℓ) where
  dist p q := cycleDist ℓ p.val q.val
  dist_self p := cycleDist_self (p.val_mem.1.trans p.val_mem.2) p.val
  dist_comm p q := cycleDist_comm ℓ p.val q.val
  dist_triangle p q r := cycleDist_triangle p.val_mem q.val_mem r.val_mem

@[simp]
theorem dist_point {ℓ : ℝ} (p q : Point ℓ) :
    dist p q = cycleDist ℓ p.val q.val := rfl

/-- Left endpoint of a nonnegative-length cycle. -/
def zeroPoint {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : Point ℓ := ⟨0, le_rfl, hℓ⟩

/-- Right endpoint before endpoint gluing. -/
def lastPoint {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : Point ℓ := ⟨ℓ, hℓ, le_rfl⟩

@[simp]
theorem dist_endpoints {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    dist (zeroPoint hℓ) (lastPoint hℓ) = 0 := cycleDist_endpoints hℓ

/-- The two representatives of the glued endpoint have identical distances. -/
theorem dist_zeroPoint_eq_lastPoint {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (p : Point ℓ) :
    dist (zeroPoint hℓ) p = dist (lastPoint hℓ) p :=
  dist_congr_right (dist_endpoints hℓ)

/-- Closed-interval coordinates remain valid under any nonnegative scaling. -/
def scalePoint {ℓ : ℝ} (c : ℝ) (hc : 0 ≤ c) (p : Point ℓ) : Point (c * ℓ) :=
  ⟨c * p.val, mul_nonneg hc p.val_mem.1,
    mul_le_mul_of_nonneg_left p.val_mem.2 hc⟩

theorem dist_scalePoint {ℓ : ℝ} (c : ℝ) (hc : 0 ≤ c) (p q : Point ℓ) :
    dist (scalePoint c hc p) (scalePoint c hc q) = c * dist p q :=
  cycleDist_mul hc ℓ p.val q.val

/-- The actual metric cycle, obtained by identifying zero-distance points. -/
abbrev Cycle (ℓ : ℝ) := SeparationQuotient (Point ℓ)

/-- Projection from a coordinate to the metric cycle. -/
noncomputable def mk {ℓ : ℝ} (p : Point ℓ) : Cycle ℓ := SeparationQuotient.mk p

@[simp]
theorem dist_mk {ℓ : ℝ} (p q : Point ℓ) :
    dist (mk p) (mk q) = cycleDist ℓ p.val q.val := rfl

/-- The quotient glues exactly the endpoint pair, with no further identifications. -/
theorem mk_eq_mk_iff {ℓ : ℝ} (p q : Point ℓ) :
    mk p = mk q ↔ p.val = q.val ∨
      (p.val = 0 ∧ q.val = ℓ) ∨ (p.val = ℓ ∧ q.val = 0) := by
  rw [mk, mk, SeparationQuotient.mk_eq_mk, Metric.inseparable_iff]
  exact cycleDist_eq_zero_iff p.val_mem q.val_mem

@[simp]
theorem mk_endpoints {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    mk (zeroPoint hℓ) = mk (lastPoint hℓ) := by
  apply dist_eq_zero.mp
  exact dist_endpoints hℓ

/-- At length zero even the coordinate interval consists of one point. -/
instance instUniquePointZero : Unique (Point 0) where
  default := zeroPoint le_rfl
  uniq p := Point.ext (le_antisymm p.val_mem.2 p.val_mem.1)

/-- The degenerate metric cycle is a single point. -/
noncomputable instance instUniqueCycleZero : Unique (Cycle 0) where
  default := mk (zeroPoint le_rfl)
  uniq _ := Subsingleton.elim _ _

end LevyMaps.CycleDistance
