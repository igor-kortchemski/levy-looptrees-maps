module

public import LevyMaps.Statements.Definitions
public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Statements.MapDefinitions
public import LevyMaps.Proofs.Labels.GapTrace
public import LevyMaps.Proofs.Theorem12.RegularBridge
public import LevyMaps.Proofs.Theorem12.SeparatingPair
public import LevyMaps.Proofs.Theorem12.TreeCodeLimit
public import LevyMaps.Proofs.Theorem12.MapLimit
public import LevyMaps.Proofs.Theorem12.RegularExcursion
public import LevyMaps.Proofs.Theorem12.SeparationLimits
public import LevyMaps.Proofs.Labels.RandomGaps
public import LevyMaps.Proofs.Theorem12.SpinePairs
public import LevyMaps.Proofs.Levy.MaximalInequality
public import LevyMaps.Proofs.Theorem62.ProcessesConverge
public import LevyMaps.Proofs.Looptree.ZeroDistance
public import LevyMaps.Proofs.Looptree.SamePointCount

/-!
# Lemmas 5.2, 6.1, 4.3, 4.9, 4.11 and a variant of Proposition 4.10

Results on the looptrees, the labels and the distances of the maps, with two companion statements for the pairs of points of
Lemmas 4.3 and 4.9. No new definition is introduced.
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod BGW.MetricMeasure
open scoped NNReal ENNReal unitInterval

/-! ## Lemma 5.2 -/

/-- **Lemma 5.2.** There is a constant `C` such that, for every Lévy process `X` without negative jumps and all
`t ≥ 0`, `x > 0`,
`P(sup_{s ≤ t} |X_s| > x) + t π((x,∞)) ≤ C t (2 d⁺ / x + ψ(1/x))`.
The constant is chosen before the probability space, the triple and the process.

The hypotheses on the triple are `β ≥ 0`, `π` carried by `(0,∞)` and `∫ (r ∧ r²) π(dr) < ∞`. Infinite variation, a
standing assumption of the paper and a part of `LevyTriple.Admissible`, is not assumed. The time `t = 0` is included.
The right side is a nonnegative real number, so `ENNReal.ofReal` does not truncate it. -/
theorem levy_maximal_inequality :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {T : LevyTriple} {X : Ω → DLoc}, 0 ≤ T.β → T.π (Iic 0) = 0 →
      Integrable (fun r : ℝ => min r (r ^ 2)) T.π → IsLevyProcess T X P →
      ∀ (t : ℝ≥0) {x : ℝ}, 0 < x →
        P {ω | ∃ s ≤ t, x < |DLoc.eval s (X ω)|} + t * T.π (Ioi x) ≤
          ENNReal.ofReal (C * t * (2 * max T.d 0 * x⁻¹ + T.psi x⁻¹)) := by
  exact exists_levy_maximal_const

/-! ## Lemma 6.1 -/

section Convergence

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {T : ι → LevyTriple} {X : ∀ i, Ω i → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}

/-- **Lemma 6.1.** Suppose that for every `t > 0` the transition densities of the Lévy processes `X i` at time `t`
converge uniformly to that of `X'`. Then, for the Skorokhod `J₁` topology, there is convergence in law of
the processes on `[0,b]` for every `b > 0`, of the bridges from `0` to `x` with unit duration for every real `x`, and of
the normalized excursions.

The paper assumes convergence for `t ≥ 0`, but there is no density at `t = 0`. The paper states the first convergence
for paths on `[0,∞)`; the space `DLoc` of these paths has no topology in the library, and since `X'` has almost surely
no jump at a fixed `b`, convergence on `[0,b]` for every `b` is the same thing. The parameter `λ → ∞` of the paper is
replaced by any countably generated filter, as in Theorem 6.2. -/
theorem levyProcesses_converge (hT : ∀ i, (T i).Admissible)
    (hX : ∀ i, IsLevyProcess (T i) (X i) (P i)) (hint : ∀ i, HasIntegrableCharFun (X i) (P i))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun i => transitionDensity (X i) (P i) t)
      (transitionDensity X' P' t) l) :
    (∀ b : ℝ≥0, 0 < b → TendstoInDistribution (fun i ω => DLoc.restrict b (X i ω)) l
      (fun ω => DLoc.restrict b (X' ω)) P P') ∧
    (∀ (x : ℝ) (Q : ι → ProbabilityMeasure (D 1 ℝ)) (Q' : ProbabilityMeasure (D 1 ℝ)),
      (∀ i, IsBridgeLawTo (X i) (P i) x (Q i)) → IsBridgeLawTo X' P' x Q' → Tendsto Q l (𝓝 Q')) ∧
    ∀ (Q : ι → ProbabilityMeasure (D 1 ℝ)) (Q' : ProbabilityMeasure (D 1 ℝ)),
      (∀ i, IsBridgeLaw (X i) (P i) (Q i)) → IsBridgeLaw X' P' Q' →
        Tendsto (fun i => (Q i).map vervaatD) l (𝓝 (Q'.map vervaatD)) := by
  exact tendsto_processes_of_density hT hX hint hT' hX' hint' hconv

end Convergence

/-! ## The pairs of Lemmas 4.3 and 4.9 -/

/-- Companion to Lemmas 4.3 and 4.9: the relation `SamePoint`, in the words of the paper. For a path without negative
jumps and `a ≤ b`, it says that either `f(a) = f(b) = inf_{[a,b]} f`, or `f` jumps at `a` and `b` is the first time after
`a` at which `f` takes the value `f(a-)`. The first time is written with `IsLeast`, so it exists: the infimum of the empty
set plays no role. -/
theorem samePoint_iff {f : D 1 ℝ} (hf : NoNegJump f) {a b : I} (hab : a ≤ b) :
    SamePoint f a b ↔ (f a = f b ∧ f a = pathInf f a b) ∨
      (Function.leftLim f a < f a ∧ IsLeast {t : I | a < t ∧ f t = Function.leftLim f a} b) := by
  exact samePoint_iff_first_return hf hab

/-- Companion to Lemma 4.9: the property `Separates`, in the words of the paper. -/
theorem separates_iff {f : D 1 ℝ} {z : I → ℝ} {d : I → I → ℝ} :
    Separates f z d ↔ ∀ a u b : I, SeparatingPair f a u b → ∀ t : I, t < a ∨ b < t →
      min (z u - z a) (z u - z b) ≤ d u t := by
  exact separates_iff_min

section Excursion

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : LevyTriple} {X : Ω → DLoc}

/-! ## Lemma 4.3 -/

/-- **Lemma 4.3, the equivalence.** Almost surely, for every `a > 0` and all `s < t` in `[0,1]`, the times `s` and `t`
are at distance `0` in the looptree `Loop^a` of the excursion if and only if either the excursion takes at `s` and `t`
its minimum on `[s,t]`, or it jumps at `s` and `t` is the first later time at which it takes the value of its left limit at
`s` (see `samePoint_iff`).

The paper allows `a = 0`. This is false without jumps: the excursion is then continuous and all distances for
`a = 0` vanish. The case `a = 0` is true when `β = 0`; it is not stated here. The paper also requires no jump
at `s` in the first alternative. This is automatic, because the excursion goes almost surely below its value at a jump
time immediately after it. The almost sure event does not depend on `a`. -/
theorem looptreeDist_eq_zero_iff {Q : Measure (D 1 ℝ)} (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂Q, ∀ a : ℝ, 0 < a → ∀ s t : I, s < t →
      (looptreeDist a (vervaatD f) s t = 0 ↔ SamePoint (vervaatD f) s t) := by
  filter_upwards [hQ.ae_regularExcursion hT hX hint] with f hf a ha s t hst
  exact hf.looptreeDist_eq_zero_iff ha hst

/-- **Lemma 4.3, the count.** Almost surely, for every `a > 0` and every `s` in `[0,1]`, at most two times other than
`s`, before or after it, are at distance `0` from `s` in `Loop^a`; and if the excursion jumps at `s`, there is exactly one
such time after `s`.

The paper says that without a jump at `s` there are one or two such times `t > s`. There may be none, for instance for
`s = 1`, or at a strict local maximum which is not a jump time. The bound `2` is stated here for the times on both
sides of `s`, which contains the bound for the times after `s`: a point of the looptree is visited at most three
times. `Set.encard` is infinite for an infinite set, so the bound also says that the set is finite. -/
theorem looptreeDist_eq_zero_count {Q : Measure (D 1 ℝ)} (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) :
    ∀ᵐ f ∂Q, ∀ a : ℝ, 0 < a → ∀ s : I,
      {t : I | t ≠ s ∧ looptreeDist a (vervaatD f) s t = 0}.encard ≤ 2 ∧
      (Function.leftLim (vervaatD f) s < vervaatD f s →
        ∃! t : I, s < t ∧ looptreeDist a (vervaatD f) s t = 0) := by
  filter_upwards [hQ.ae_regularExcursion hT hX hint] with f hf a ha s
  refine ⟨?_, fun hs => ?_⟩
  · refine (Set.encard_le_encard ?_).trans (hf.encard_samePoint_le s)
    rintro t ⟨hne, h0⟩
    rcases lt_or_gt_of_ne hne with h | h
    · refine Or.inl ⟨h, (hf.looptreeDist_eq_zero_iff ha h).1 ?_⟩
      rw [looptreeDist_comm]
      exact h0
    · exact Or.inr ⟨h, (hf.looptreeDist_eq_zero_iff ha h).1 h0⟩
  · obtain ⟨t, ⟨hst, h⟩, huniq⟩ := hf.existsUnique_samePoint hs
    exact ⟨t, ⟨hst, (hf.looptreeDist_eq_zero_iff ha hst).2 h⟩,
      fun y hy => huniq y ⟨hy.1, (hf.looptreeDist_eq_zero_iff ha hy.1).1 hy.2⟩⟩

/-! ## Proposition 4.10 -/

/-- **Variant of Proposition 4.10 for the normalized excursion.** Let `(e, Z)` be the excursion with its labels `Z^{1/3}`. Almost
surely, for almost every `u` in `[0,1]`, for every `ε > 0` and every small enough `r > 0`, there are `a ≤ u ≤ b` which code
the same point or two points of one loop of the looptree, such that `Z_u - Z_a ≥ r`, `Z_u - Z_b ≥ r`, and both `a` and `b`
are at distance at most `r^{2(1-ε)}` from `u` in the looptree.

The paper states this at the time `0` of the infinite looptree coded by two independent copies of the Lévy process.
Here that time is replaced by almost every time `u` of the excursion, that is by an independent uniform time, which is
the form used for Theorem 1.2. So this is a variant of the proposition, and not its statement in the infinite
looptree. The pairs are those of (4.1) and (4.2), with the condition of a jump at `a` added in the second case of
(4.1). -/
theorem exists_separatingPair_near {Q : Measure (D 1 ℝ)} (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q) {L : Measure (D 1 ℝ × C(I, ℝ))}
    (hL : IsLabelledLaw (1 / 3) (Q.map vervaatD) L) :
    ∀ᵐ p ∂L, ∀ᵐ u : I, ∀ ε : ℝ, 0 < ε → ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a b : I,
      SeparatingPair p.1 a u b ∧ r ≤ p.2 u - p.2 a ∧ r ≤ p.2 u - p.2 b ∧
        looptreeDist 1 p.1 u a ≤ r ^ (2 * (1 - ε)) ∧ looptreeDist 1 p.1 u b ≤ r ^ (2 * (1 - ε)) := by
  have hQp : IsProbabilityMeasure Q := hQ.isProbabilityMeasure
  have hLp : IsProbabilityMeasure L := by
    obtain ⟨κ, hκ, hL_eq, -⟩ := hL
    have : IsProbabilityMeasure (Q.map vervaatD) :=
      (Measure.isProbabilityMeasure_map_iff measurable_vervaatD.aemeasurable).2 hQp
    rw [hL_eq]
    infer_instance
  filter_upwards [hQ.ae_exists_separatingPair_both hT hX hint hL,
    mapLimit_ae_regularExcursion_L (Q := ⟨Q, hQp⟩) hT hX hint hQ hL] with p hp hreg
  have h0 : ∀ t, p.1 0 ≤ p.1 t := hreg.apply_zero_le
  have hall : ∀ᵐ u : I, ∀ n : ℕ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ a b : I,
      SeparatingPair p.1 a u b ∧ p.2 a ≤ p.2 u - r ∧ p.2 b ≤ p.2 u - r ∧
        pathLoopDist 1 p.1 u a ≤ r ^ (2 * (1 - 1 / ((n : ℝ) + 2))) ∧
        pathLoopDist 1 p.1 u b ≤ r ^ (2 * (1 - 1 / ((n : ℝ) + 2))) := by
    refine ae_all_iff.2 fun n => hp _ (by positivity) ?_
    rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  filter_upwards [hall] with u hu ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hn' : 1 / ((n : ℝ) + 2) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn
    nlinarith
  filter_upwards [hu n, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with r ⟨a, b, hsep, ha, hb, hda, hdb⟩ hr
  have hpow : r ^ (2 * (1 - 1 / ((n : ℝ) + 2))) ≤ r ^ (2 * (1 - ε)) :=
    Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le (by linarith)
  have hdist := NoNegJump.pathLoopDist_eq_looptreeDist hreg.leftLim_le h0 1
  exact ⟨a, b, hsep, by linarith, by linarith, by rw [← hdist]; exact hda.trans hpow,
    by rw [← hdist]; exact hdb.trans hpow⟩

/-! ## Lemma 4.9 -/

/-- **Lemma 4.9, deterministic form.** Let `t j` be labelled trees with `M j → ∞` vertices, which code maps, and let `d j`
be numbers indexed by pairs of positions, with the properties of the distances in these maps between the vertices listed
by the positions (`TreeCode.IsCornerDist`). Suppose that the rescaled paths converge to a regular excursion `f`, the
rescaled labels to `z` and the rescaled `d j` to `c`. Then for all `a ≤ u ≤ b` such that `a` and `b` code the same point
or two points of one loop, and all `t` outside `[a,b]`, `c(u,t) ≥ min (z u - z a) (z u - z b)` (see `separates_iff`).

Nothing is random and no law of maps is fixed: the statement applies to every sequence of trees and numbers as above. In
the paper the second case of (4.1) does not require a jump at `a`; the lemma is then false for the Brownian excursion, and
the jump is required here (see `samePoint_iff`). The paper takes `0 < u < 1`; at `u = 0` and `u = 1` the assertion is
trivial. The hypothesis `TreeCode.IsCornerDist` does not say that `d j` is the graph distance of the coded map. Only its
field `label_le`, the discrete form of the inequality on closed intervals, is needed here; the theorem is the passage to the
limit. For every tree with at least two vertices, numbers with all these properties exist (`TreeCode.exists_isCornerDist`,
whose proof takes the graph distances between the corners). -/
theorem separates_of_tendsto_treeCode {f : D 1 ℝ} {z : C(I, ℝ)} {c : C(I × I, ℝ)} (hf : RegularExcursion f)
    {M : ℕ → ℕ} {r : ℕ → ℝ} (hM : Tendsto M atTop atTop) (hr : Tendsto r atTop atTop) {t : ℕ → TreeCode}
    {d : ℕ → ℕ → ℕ → ℕ} (hsize : ∀ j, (t j).size = M j) (hd : ∀ j, (t j).IsCornerDist (d j))
    (hpath : Tendsto (fun j => wordPath (M j) (r j) (t j).word) atTop (𝓝 f))
    (hz : Tendsto (fun j => gridPath (M j) fun i => ((t j).label i : ℝ) / √(2 * r j)) atTop (𝓝 z))
    (hc : Tendsto (fun j => gridMatrix (M j) fun i l => (d j i l : ℝ) / √(2 * r j)) atTop (𝓝 c)) :
    Separates f z fun s u => c (s, u) := by
  exact separates_of_treeCode hf hM hr hsize hd hpath hz hc

/-- **Lemma 4.9.** For each `j` let `Λ' j` be the joint law of the rescaled path, the rescaled labels and the rescaled
distances of a random labelled tree with `M j` vertices, which codes a map, where `M j → ∞` and the scale `r j → ∞`. Let `Λ`
be any limit in law of the `Λ' j` for which almost every path is a regular excursion; this holds for the excursion of the paper.
Then `Λ`-almost surely, for all `a ≤ u ≤ b` such that `a` and `b` code the same point or two points of one loop, and all `t`
outside `[a,b]`, `D(u,t) ≥ min (Z_u - Z_a) (Z_u - Z_b)`.

This holds for *every* joint limit, along any sequence, so for every subsequential limit, as in the paper. The distances are given
by numbers with the properties `TreeCode.IsCornerDist` of the distances in the maps between the vertices listed by the
positions; see `separates_of_tendsto_treeCode` for this hypothesis and for the correction of (4.1). -/
theorem ae_separates_of_tendsto_jointLaw {M : ℕ → ℕ} {r : ℕ → ℝ} (hM : Tendsto M atTop atTop)
    (hr : Tendsto r atTop atTop)
    {Λ' : ℕ → ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))}
    {Λ : ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))}
    (hcode : ∀ j, ∀ᵐ x ∂(Λ' j : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))),
      ∃ (t : TreeCode) (d : ℕ → ℕ → ℕ), t.size = M j ∧ t.IsCornerDist d ∧
        x.1.1 = wordPath (M j) (r j) t.word ∧
        x.1.2 = gridPath (M j) (fun i => (t.label i : ℝ) / √(2 * r j)) ∧
        x.2 = gridMatrix (M j) fun i l => (d i l : ℝ) / √(2 * r j))
    (hreg : ∀ᵐ x ∂(Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))), RegularExcursion x.1.1)
    (hlim : Tendsto Λ' atTop (𝓝 Λ)) :
    ∀ᵐ x ∂(Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))),
      Separates x.1.1 x.1.2 fun s t => x.2 (s, t) := by
  exact ae_separates_of_jointLaw hM hr hcode hreg hlim

/-- **Consequence of Lemma 4.9 for the limits of Theorem 1.2.** Under the hypotheses of Theorem 1.2, let `ν` be the limit in law of the
rescaled maps along a subsequence. Then `ν` is the law of the space coded by a random pseudo-distance `D` on `[0,1]`,
defined jointly with the excursion `e` and its labels `Z`, such that almost surely, for all `a ≤ u ≤ b` such that `a` and `b`
code the same point or two points of one loop, and all `t` outside `[a,b]`, `D(u,t) ≥ min (Z_u - Z_a) (Z_u - Z_b)`.

This is a consequence of Lemma 4.9 and not the lemma itself: it asserts the existence of *one* joint law `Λ` of `((e, Z), D)`
for each limit of the maps, as in `exists_subseq_tendsto_codeSpace`. The assertion for *every* joint limit is
`ae_separates_of_tendsto_jointLaw`. The correction of (4.1) is the same as there. -/
theorem exists_separates_of_tendsto_rescaledMapLaw {Q : ProbabilityMeasure (D 1 ℝ)} (hT : T.Admissible)
    (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P) (hQ : IsBridgeLaw X P Q)
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : IsLabelledLaw (1 / 3) ((Q : Measure (D 1 ℝ)).map vervaatD) L)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)]
    (hμ : ∀ k, DependsOnFaceDegrees (μ k)) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k)
    (hr' : Tendsto r atTop atTop)
    (hB : Tendsto (fun k => bridgePathLaw (μ k) (r k)) atTop (𝓝 Q))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {ν : ProbabilityMeasure MeasuredGHSpace.{0}}
    (hν : Tendsto (fun j => rescaledMapLaw (μ (φ j)) (r (φ j)) (hr (φ j))) atTop (𝓝 ν)) :
    ∃ Λ : ProbabilityMeasure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ)),
      (Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))).map Prod.fst = L ∧
      Λ.map (fun x => codeSpace x.2) = ν ∧
      ∀ᵐ x ∂(Λ : Measure ((D 1 ℝ × C(I, ℝ)) × C(I × I, ℝ))), x.2 ∈ pseudometricCodes ∧
        Separates x.1.1 x.1.2 fun s t => x.2 (s, t) := by
  exact exists_separates_of_mapLaw hT hX hint hQ hL hN μ hμ hr hr' hB hφ hν

end Excursion

/-! ## Lemma 4.11 -/

/-- **Lemma 4.11.** Let `F` be a random subset of `[0,∞)` whose complement is the union of the disjoint random intervals
`(g i, d i)`, and let `l i j ≥ d i - g i` be random lengths, `j` being one of two sides. Let `B none` be a Brownian
motion and, on each gap `i` and each side `j`, take the bridge of duration `l i j` from `B none (g i)` to `B none (d i)`
driven by the Brownian motion `B (some (i, j))` (see `drivenBridge`). All these Brownian motions are independent, and
their family is independent of the intervals and lengths. Then for every `ε > 0`, almost surely, for every small enough
`r > 0`, with `H = r^{2(1-ε)}`, either `B none` is at most `-r` at a point of `F ∩ [0,H]`, or there is a gap with
`g i < H` on which both bridges are at most `-r`, each at a time at most `H` and at most its duration.

Points made explicit here:
* the hypothesis on the complement implies that `F` is closed and contains `0`;
* some intervals may be empty (`d i ≤ g i`), so that the number of gaps may be finite and random; the conclusion only
  concerns true gaps, `g i < d i`;
* `d i` is a real number, so all gaps are bounded, as is necessary to speak of a bridge over a gap. Hence `F` is
  unbounded;
* the paper says "independently" for the Brownian motion and the bridges; this is `hindep` and `hindep'`. The random
  set is a function of the intervals up to a null set, so it needs no hypothesis of its own;
* the paper samples the bridges conditionally on their end values and lengths. Bridges driven by independent Brownian
  motions have the same joint law. -/
theorem ae_eventually_trace_or_randomGap {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → Set ℝ≥0} {g d : ℕ → Ω → ℝ≥0} {l : ℕ → Bool → Ω → ℝ≥0}
    {B : Option (ℕ × Bool) → ℝ≥0 → Ω → ℝ}
    (hg : ∀ i, Measurable (g i)) (hd : ∀ i, Measurable (d i)) (hl : ∀ i j, Measurable (l i j))
    (hF : ∀ᵐ ω ∂P, (F ω)ᶜ = ⋃ i, Ioo (g i ω) (d i ω))
    (hdisj : ∀ᵐ ω ∂P, Pairwise fun i i' => Disjoint (Ioo (g i ω) (d i ω)) (Ioo (g i' ω) (d i' ω)))
    (hlen : ∀ᵐ ω ∂P, ∀ i j, d i ω ≤ g i ω + l i j ω)
    (hB : ∀ k, IsBrownianReal (B k) P) (hindep : iIndepFun (fun k ω t => B k t ω) P)
    (hindep' : IndepFun (fun ω => (fun i => (g i ω, d i ω), fun i j => l i j ω))
      (fun ω k t => B k t ω) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ r : ℝ≥0 in 𝓝[>] 0,
      (∃ t ∈ F ω, t ≤ r ^ (2 * (1 - ε)) ∧ B none t ω ≤ -r) ∨
        ∃ i, g i ω < d i ω ∧ g i ω < r ^ (2 * (1 - ε)) ∧
          ∀ j, ∃ t ≤ min (l i j ω) (r ^ (2 * (1 - ε))),
            drivenBridge (fun s => B (some (i, j)) s ω) (l i j ω) (B none (g i ω) ω) (B none (d i ω) ω) t
              ≤ -r := by
  exact ae_eventually_trace_or_gap_random hg hd hl hF hdisj hlen hB hindep hindep' hε

end LevyMaps
