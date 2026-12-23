module

public import LevyMaps.Statements.LabelledLooptree
public import LevyMaps.Proofs.Theorem62.BridgeCodes
public import LevyMaps.Proofs.Theorem62.FreeAndBridges

/-!
# Proof of Theorem 6.2
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Skorokhod
open scoped NNReal unitInterval

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
  {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
  [∀ i, IsProbabilityMeasure (P i)] {T : ι → LevyTriple} {X : ∀ i, Ω i → DLoc}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P'] {T' : LevyTriple}
  {X' : Ω' → DLoc}

/-- A bridge to `0` exists for every admissible Lévy process with integrable characteristic function. -/
private theorem exists_isBridgeLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P) :
    ∃ Q : Measure (D 1 ℝ), IsBridgeLaw X P Q :=
  (existsUnique_isBridgeLaw_aux hT hX hint (transitionDensity_one_pos hT hX hint 0)).exists

/-- Bridges to `0` can be chosen for a sequence of Lévy processes. -/
private theorem exists_bridgeLaw_seq {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple}
    {X : ∀ n, Ω n → DLoc} (hT : ∀ n, (T n).Admissible)
    (hX : ∀ n, IsLevyProcess (T n) (X n) (P n))
    (hint : ∀ n, HasIntegrableCharFun (X n) (P n)) :
    ∃ Q : ℕ → Measure (D 1 ℝ), ∀ n, IsBridgeLaw (X n) (P n) (Q n) := by
  choose Q hQ using fun n => exists_isBridgeLaw (hT n) (hX n) (hint n)
  exact ⟨Q, hQ⟩

omit [l.IsCountablyGenerated] in
/-- Transition densities along a sequence tending to the filter converge uniformly. -/
private theorem tendstoUniformly_transitionDensity_comp
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → DLoc} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {X' : Ω' → DLoc}
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun i => transitionDensity (X i) (P i) t)
      (transitionDensity X' P' t) l)
    {u : ℕ → ι} (hu : Tendsto u atTop l) :
    ∀ t : ℝ≥0, 0 < t → TendstoUniformly
      (fun n => transitionDensity (X (u n)) (P (u n)) t) (transitionDensity X' P' t) atTop := by
  intro t ht v hv
  exact (hu.eventually ((hconv t ht) v hv)).mono fun _ hn x => hn x

/-- A constant sequence of transition densities converges uniformly to itself. -/
private theorem tendstoUniformly_transitionDensity_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → DLoc} :
    ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun _ : ℕ => transitionDensity X P t)
      (transitionDensity X P t) atTop := by
  intro t _ v hv
  exact Filter.Eventually.of_forall fun _ x => refl_mem_uniformity hv

/-- Filter convergence of labelled looptrees follows from convergence along every sequence. -/
private theorem labelledLooptreesConverge_of_seq {Q : ι → Measure (D 1 ℝ)}
    {Q' : Measure (D 1 ℝ)}
    (hseq : ∀ u : ℕ → ι, Tendsto u atTop l → LabelledLooptreesConverge atTop (Q ∘ u) Q')
    (hconst : ∀ i, LabelledLooptreesConverge atTop (fun _ : ℕ => Q i) (Q i))
    (hconst' : LabelledLooptreesConverge atTop (fun _ : ℕ => Q') Q') :
    LabelledLooptreesConverge l Q Q' := by
  intro L L' hLprob hL'prob hL hL'
  refine ⟨?_, ?_, ?_⟩
  · intro i
    exact ((hconst i) (fun _ : ℕ => L i) (L i) (fun _ => hL i) (hL i)).forall_aemeasurable 0
  · exact (hconst' (fun _ : ℕ => L') L' (fun _ => hL') hL').aemeasurable_limit
  · apply tendsto_iff_seq_tendsto.mpr
    intro u hu
    exact (hseq u hu (fun n => L (u n)) L' (fun n => hL (u n)) hL').tendsto

/-- Sequential convergence of the laws of the processes, given bridges to `0`. -/
private theorem labelledLooptreesConverge_process_bridges
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T' : LevyTriple} {X' : Ω' → DLoc}
    (hT : ∀ n, (T n).Admissible) (hX : ∀ n, IsLevyProcess (T n) (X n) (P n))
    (hint : ∀ n, HasIntegrableCharFun (X n) (P n)) (hT' : T'.Admissible)
    (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    {Q : ℕ → Measure (D 1 ℝ)} [Qprob : ∀ n, IsProbabilityMeasure (Q n)]
    {Q' : Measure (D 1 ℝ)} [Q'prob : IsProbabilityMeasure Q']
    (hQ : ∀ n, IsBridgeLaw (X n) (P n) (Q n)) (hQ' : IsBridgeLaw X' P' Q') :
    LabelledLooptreesConverge atTop (fun n => (P n).map fun ω => DLoc.restrict 1 (X n ω))
      (P'.map fun ω => DLoc.restrict 1 (X' ω)) := by
  have hcodes : CodesConverge univ Q Q' :=
    codesConverge_bridge hT hX hint hT' hX' hint' hconv hQ hQ'
  exact labelledLooptreesConverge_process hT hX hint hT' hX' hint' hconv hQ hQ' hcodes

/-- Sequential convergence of the laws of the processes. -/
private theorem labelledLooptreesConverge_process_aux
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T' : LevyTriple} {X' : Ω' → DLoc}
    (hT : ∀ n, (T n).Admissible) (hX : ∀ n, IsLevyProcess (T n) (X n) (P n))
    (hint : ∀ n, HasIntegrableCharFun (X n) (P n)) (hT' : T'.Admissible)
    (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop) :
    LabelledLooptreesConverge atTop (fun n => (P n).map fun ω => DLoc.restrict 1 (X n ω))
      (P'.map fun ω => DLoc.restrict 1 (X' ω)) := by
  obtain ⟨q, hq⟩ := exists_bridgeLaw_seq hT hX hint
  obtain ⟨q', hq'⟩ := exists_isBridgeLaw hT' hX' hint'
  exact labelledLooptreesConverge_process_bridges hT hX hint hT' hX' hint' hconv
    (Q := q) (Q' := q') (Qprob := fun n => (hq n).isProbabilityMeasure)
    (Q'prob := hq'.isProbabilityMeasure) hq hq'

/-- Sequential convergence of the laws of the bridges to `x`, given bridges to `0`. -/
private theorem labelledLooptreesConverge_bridgeTo_bridges
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T' : LevyTriple} {X' : Ω' → DLoc}
    (hT : ∀ n, (T n).Admissible) (hX : ∀ n, IsLevyProcess (T n) (X n) (P n))
    (hint : ∀ n, HasIntegrableCharFun (X n) (P n)) (hT' : T'.Admissible)
    (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop) (x : ℝ)
    {Q₀ : ℕ → Measure (D 1 ℝ)} [Q₀prob : ∀ n, IsProbabilityMeasure (Q₀ n)]
    {Q₀' : Measure (D 1 ℝ)} [Q₀'prob : IsProbabilityMeasure Q₀']
    (hQ₀ : ∀ n, IsBridgeLaw (X n) (P n) (Q₀ n)) (hQ₀' : IsBridgeLaw X' P' Q₀')
    {Q : ℕ → Measure (D 1 ℝ)} {Q' : Measure (D 1 ℝ)}
    (hQ : ∀ n, IsBridgeLawTo (X n) (P n) x (Q n)) (hQ' : IsBridgeLawTo X' P' x Q') :
    LabelledLooptreesConverge atTop Q Q' := by
  have hcodes : CodesConverge univ Q₀ Q₀' :=
    codesConverge_bridge hT hX hint hT' hX' hint' hconv hQ₀ hQ₀'
  exact labelledLooptreesConverge_bridgeTo hT hX hint hT' hX' hint' hconv hQ₀ hQ₀' hcodes x hQ hQ'

/-- Sequential convergence of the laws of the bridges to `x`. -/
private theorem labelledLooptreesConverge_bridgeTo_aux
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {T : ℕ → LevyTriple} {X : ∀ n, Ω n → DLoc}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {T' : LevyTriple} {X' : Ω' → DLoc}
    (hT : ∀ n, (T n).Admissible) (hX : ∀ n, IsLevyProcess (T n) (X n) (P n))
    (hint : ∀ n, HasIntegrableCharFun (X n) (P n)) (hT' : T'.Admissible)
    (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun n => transitionDensity (X n) (P n) t)
      (transitionDensity X' P' t) atTop)
    (x : ℝ) {Q : ℕ → Measure (D 1 ℝ)} {Q' : Measure (D 1 ℝ)}
    (hQ : ∀ n, IsBridgeLawTo (X n) (P n) x (Q n)) (hQ' : IsBridgeLawTo X' P' x Q') :
    LabelledLooptreesConverge atTop Q Q' := by
  obtain ⟨q, hq⟩ := exists_bridgeLaw_seq hT hX hint
  obtain ⟨q', hq'⟩ := exists_isBridgeLaw hT' hX' hint'
  exact labelledLooptreesConverge_bridgeTo_bridges hT hX hint hT' hX' hint' hconv x
    (Q₀ := q) (Q₀' := q') (Q₀prob := fun n => (hq n).isProbabilityMeasure)
    (Q₀'prob := hq'.isProbabilityMeasure) hq hq' hQ hQ'

/-- Constant sequential convergence of the laws of the processes. -/
private theorem labelledLooptreesConverge_process_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P) :
    LabelledLooptreesConverge atTop
      (fun _ : ℕ => P.map fun ω => DLoc.restrict 1 (X ω))
      (P.map fun ω => DLoc.restrict 1 (X ω)) :=
  labelledLooptreesConverge_process_aux (Ω := fun _ : ℕ => Ω) (P := fun _ : ℕ => P)
    (T := fun _ : ℕ => T) (X := fun _ : ℕ => X) (fun _ => hT) (fun _ => hX) (fun _ => hint)
    hT hX hint tendstoUniformly_transitionDensity_const

/-- Constant sequential convergence of the laws of the bridges to `x`. -/
private theorem labelledLooptreesConverge_bridgeTo_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {x : ℝ} {Q : Measure (D 1 ℝ)} (hQ : IsBridgeLawTo X P x Q) :
    LabelledLooptreesConverge atTop (fun _ : ℕ => Q) Q :=
  labelledLooptreesConverge_bridgeTo_aux (Ω := fun _ : ℕ => Ω) (P := fun _ : ℕ => P)
    (T := fun _ : ℕ => T) (X := fun _ : ℕ => X) (fun _ => hT) (fun _ => hX) (fun _ => hint)
    hT hX hint tendstoUniformly_transitionDensity_const x (Q := fun _ : ℕ => Q) (Q' := Q)
    (fun _ => hQ) hQ

/-- Constant sequential convergence of the laws of the excursions. -/
private theorem labelledLooptreesConverge_excursion_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : Ω → DLoc}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {Q : Measure (D 1 ℝ)} (hQ : IsBridgeLaw X P Q) :
    LabelledLooptreesConverge atTop (fun _ : ℕ => Q.map vervaatD) (Q.map vervaatD) :=
  labelledLooptreesConverge_excursion (Ω := fun _ : ℕ => Ω) (P := fun _ : ℕ => P)
    (T := fun _ : ℕ => T) (X := fun _ : ℕ => X) (fun _ => hT) (fun _ => hX) (fun _ => hint)
    hT hX hint tendstoUniformly_transitionDensity_const (Q := fun _ : ℕ => Q) (Q' := Q)
    (fun _ => hQ) hQ

/-- Theorem 6.2. -/
theorem labelledLooptrees_converge_aux (hT : ∀ i, (T i).Admissible)
    (hX : ∀ i, IsLevyProcess (T i) (X i) (P i)) (hint : ∀ i, HasIntegrableCharFun (X i) (P i))
    (hT' : T'.Admissible) (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t → TendstoUniformly (fun i => transitionDensity (X i) (P i) t)
      (transitionDensity X' P' t) l) :
    LabelledLooptreesConverge l (fun i => (P i).map fun ω => DLoc.restrict 1 (X i ω))
      (P'.map fun ω => DLoc.restrict 1 (X' ω)) ∧
    (∀ (x : ℝ) (Q : ι → Measure (D 1 ℝ)) (Q' : Measure (D 1 ℝ)),
      (∀ i, IsBridgeLawTo (X i) (P i) x (Q i)) → IsBridgeLawTo X' P' x Q' →
        LabelledLooptreesConverge l Q Q') ∧
    ∀ (Q : ι → Measure (D 1 ℝ)) (Q' : Measure (D 1 ℝ)),
      (∀ i, IsBridgeLaw (X i) (P i) (Q i)) → IsBridgeLaw X' P' Q' →
        LabelledLooptreesConverge l (fun i => (Q i).map vervaatD) (Q'.map vervaatD) := by
  have hprocess : LabelledLooptreesConverge l
      (fun i => (P i).map fun ω => DLoc.restrict 1 (X i ω))
      (P'.map fun ω => DLoc.restrict 1 (X' ω)) := by
    refine labelledLooptreesConverge_of_seq
      (Q := fun i => (P i).map fun ω => DLoc.restrict 1 (X i ω))
      (Q' := P'.map fun ω => DLoc.restrict 1 (X' ω)) ?_ ?_ ?_
    · intro u hu
      exact labelledLooptreesConverge_process_aux
        (Ω := fun n => Ω (u n)) (P := fun n => P (u n))
        (T := fun n => T (u n)) (X := fun n => X (u n))
        (fun n => hT (u n)) (fun n => hX (u n)) (fun n => hint (u n))
        hT' hX' hint' (tendstoUniformly_transitionDensity_comp hconv hu)
    · intro i
      exact labelledLooptreesConverge_process_const (hT i) (hX i) (hint i)
    · exact labelledLooptreesConverge_process_const hT' hX' hint'
  have hbridge : ∀ (x : ℝ) (Q : ι → Measure (D 1 ℝ)) (Q' : Measure (D 1 ℝ)),
      (∀ i, IsBridgeLawTo (X i) (P i) x (Q i)) → IsBridgeLawTo X' P' x Q' →
        LabelledLooptreesConverge l Q Q' := by
    intro x Q Q' hQ hQ'
    refine labelledLooptreesConverge_of_seq (Q := Q) (Q' := Q') ?_ ?_ ?_
    · intro u hu
      exact labelledLooptreesConverge_bridgeTo_aux
        (Ω := fun n => Ω (u n)) (P := fun n => P (u n))
        (T := fun n => T (u n)) (X := fun n => X (u n))
        (fun n => hT (u n)) (fun n => hX (u n)) (fun n => hint (u n))
        hT' hX' hint' (tendstoUniformly_transitionDensity_comp hconv hu) x
        (Q := fun n => Q (u n)) (Q' := Q') (fun n => hQ (u n)) hQ'
    · intro i
      exact labelledLooptreesConverge_bridgeTo_const (hT i) (hX i) (hint i) (hQ i)
    · exact labelledLooptreesConverge_bridgeTo_const hT' hX' hint' hQ'
  have hexcursion : ∀ (Q : ι → Measure (D 1 ℝ)) (Q' : Measure (D 1 ℝ)),
      (∀ i, IsBridgeLaw (X i) (P i) (Q i)) → IsBridgeLaw X' P' Q' →
        LabelledLooptreesConverge l (fun i => (Q i).map vervaatD) (Q'.map vervaatD) := by
    intro Q Q' hQ hQ'
    refine labelledLooptreesConverge_of_seq
      (Q := fun i => (Q i).map vervaatD) (Q' := Q'.map vervaatD) ?_ ?_ ?_
    · intro u hu
      exact labelledLooptreesConverge_excursion
        (Ω := fun n => Ω (u n)) (P := fun n => P (u n))
        (T := fun n => T (u n)) (X := fun n => X (u n))
        (fun n => hT (u n)) (fun n => hX (u n)) (fun n => hint (u n))
        hT' hX' hint' (tendstoUniformly_transitionDensity_comp hconv hu)
        (Q := fun n => Q (u n)) (Q' := Q') (fun n => hQ (u n)) hQ'
    · intro i
      exact labelledLooptreesConverge_excursion_const (hT i) (hX i) (hint i) (hQ i)
    · exact labelledLooptreesConverge_excursion_const hT' hX' hint' hQ'
  exact ⟨hprocess, hbridge, hexcursion⟩

end LevyMaps
