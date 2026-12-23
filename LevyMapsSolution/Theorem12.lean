module

public import LevyMaps.Palomar.ConvergenceInLaw
public import LevyMaps.Palomar.Maps12
public import LevyMaps.Palomar.SkorokhodConv
public import LevyMaps.Statements.Theorem11
public import LevyMaps.Statements.Theorem12
public import Mathlib.Probability.Kernel.Representation

/-!
# Theorem 1.2 with Mathlib only: deduction from the library

The definitions of the statement are in `LevyMaps.Palomar.Definitions12`.
-/

@[expose] public section

noncomputable section

namespace LevyMaps.Challenge12

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval Classical

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## Lévy processes and bridges -/

section Transfer

open BGW.Skorokhod BGW.MetricMeasure

/-- The same characteristics, for the library. -/
def LevyTriple.toLib (T : LevyTriple) : LevyMaps.LevyTriple := ⟨T.d, T.β, T.π⟩

theorem LevyTriple.psi_toLib (T : LevyTriple) : T.toLib.psi = T.psi := rfl

theorem lowerIndex_eq (psi : ℝ → ℝ) :
    BlumenthalGetoor.lowerIndex psi = lowerIndex psi := rfl

theorem upperIndex_eq (psi : ℝ → ℝ) :
    BlumenthalGetoor.upperIndex psi = upperIndex psi := rfl

theorem LevyTriple.Admissible.toLib {T : LevyTriple} (hT : T.Admissible) :
    T.toLib.Admissible :=
  ⟨hT.beta_nonneg, hT.measure_Iic_zero, hT.integrable_min, hT.infinite_variation⟩

variable {P : Measure Ω} {T : LevyTriple} {X : ℝ≥0 → Ω → ℝ}

/-- The process as a random element of `DLoc`. -/
def IsLevyProcess.path (hX : IsLevyProcess T X P) (ω : Ω) : DLoc :=
  ⟨fun t => X t ω, hX.cadlag ω⟩

theorem IsLevyProcess.measurable_path (hX : IsLevyProcess T X P) : Measurable hX.path := by
  refine Measurable.of_comap_le ?_
  change MeasurableSpace.comap hX.path (⨆ t : ℝ≥0, MeasurableSpace.comap (DLoc.eval t) _) ≤ _
  rw [MeasurableSpace.comap_iSup]
  refine iSup_le fun t => ?_
  rw [MeasurableSpace.comap_comp]
  exact (hX.measurable t).comap_le

theorem IsLevyProcess.toLib (hX : IsLevyProcess T X P) :
    LevyMaps.IsLevyProcess T.toLib hX.path P :=
  ⟨hX.measurable_path, hX.start, hX.indep, hX.stationary, hX.laplace⟩

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {b : I → Ω' → ℝ}

/-- The bridge as a random element of `D 1 ℝ`. -/
def IsBridge.path (hb : IsBridge X P b Q) (ω : Ω') : D 1 ℝ := ⟨fun t => b t ω, hb.cadlag ω⟩

/-- A map into `D a ℝ` is measurable when its evaluations are. -/
theorem measurable_of_eval {S : Type*} [MeasurableSpace S] {a : ℝ} (ha : 0 ≤ a) {F : S → D a ℝ}
    (hF : ∀ t, Measurable fun x => F x t) : Measurable F := by
  have hgen := measurableSpace_eq_iSup_comap_eval (T := a) (E := ℝ) (S := Set.univ) dense_univ ha
    (mem_univ _)
  refine Measurable.of_comap_le ((MeasurableSpace.comap_mono hgen.le).trans ?_)
  simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp, mem_univ, iSup_true]
  exact iSup_le fun t => (hF t).comap_le

/-- Two laws on `D a ℝ` with the same image in the product space are equal. -/
theorem ext_of_map_eval {a : ℝ} (ha : 0 ≤ a) {J : Type*} (e : Set.Icc (0 : ℝ) a → J)
    {F : D a ℝ → J → ℝ} (hF : Measurable F) (he : ∀ f t, F f (e t) = f t) {μ ν : Measure (D a ℝ)}
    (h : μ.map F = ν.map F) : μ = ν := by
  have hle : (inferInstance : MeasurableSpace (D a ℝ)) ≤ MeasurableSpace.comap F inferInstance := by
    rw [measurableSpace_eq_iSup_comap_eval (T := a) (E := ℝ) (S := Set.univ) dense_univ ha
      (mem_univ _)]
    refine iSup₂_le fun t _ => ?_
    have : (fun f : D a ℝ => f t) = (fun x : J → ℝ => x (e t)) ∘ F := by
      funext f
      exact (he f t).symm
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply (e t)).comap_le
  ext s hs
  obtain ⟨u, hu, rfl⟩ := hle s hs
  rw [← Measure.map_apply hF hu, ← Measure.map_apply hF hu, h]

theorem IsBridge.measurable_path (hb : IsBridge X P b Q) : Measurable hb.path :=
  measurable_of_eval zero_le_one hb.measurable

theorem IsBridge.toLib [IsProbabilityMeasure Q] (hX : IsLevyProcess T X P)
    (hb : IsBridge X P b Q) : LevyMaps.IsBridgeLaw hX.path P (Q.map hb.path) where
  isProbabilityMeasure := inferInstance
  terminal := by
    rw [ae_map_iff hb.measurable_path.aemeasurable
      (measurableSet_eq_fun (BGW.Skorokhod.measurable_eval _) measurable_const)]
    exact hb.terminal
  prefix_law := by
    intro a ha ha0
    let a' : I := ⟨a, a.2, ha.le⟩
    let e : Set.Icc (0 : ℝ) (a : ℝ) → Iic a' := fun t => ⟨⟨t, t.2.1, t.2.2.trans ha.le⟩, t.2.2⟩
    let F : D (a : ℝ) ℝ → Iic a' → ℝ := fun f t => f ⟨t.1, t.1.2.1, t.2⟩
    have hF : Measurable F := Measurable.of_eval fun t => BGW.Skorokhod.measurable_eval _
    have hR : Measurable (fun ω => DLoc.restrict a (hX.path ω)) :=
      (DLoc.measurable_restrict a).comp hX.measurable_path
    have hr : Measurable (restrict (E := ℝ) ha.le) :=
      measurable_of_eval a.coe_nonneg fun t => BGW.Skorokhod.measurable_eval _
    refine ext_of_map_eval a.coe_nonneg e hF (fun f t => rfl) ?_
    rw [Measure.map_map hr hb.measurable_path]
    exact (Measure.map_map hF (hr.comp hb.measurable_path)).trans
      ((hb.prefix_law a' ha0 ha).trans (Measure.map_map hF hR).symm)

/-! ## Paths -/

/-- A path as an element of `D 1 ℝ`, which is `0` if the path is not càdlàg. -/
def toD (f : I → ℝ) : D 1 ℝ := if h : IsCadlag f then ⟨f, h⟩ else ⟨fun _ => 0, IsCadlag.const⟩

theorem toD_of_isCadlag {f : I → ℝ} (h : IsCadlag f) : toD f = ⟨f, h⟩ := dite_eq_left h

theorem coe_toD {f : I → ℝ} (h : IsCadlag f) : ⇑(toD f) = f := by
  rw [toD_of_isCadlag h]
  rfl

theorem tendsto_toD_iff {f : ℕ → I → ℝ} {g : I → ℝ} (hf : ∀ k, IsCadlag (f k)) (hg : IsCadlag g) :
    Tendsto (fun k => toD (f k)) atTop (𝓝 (toD g)) ↔ SkorokhodConv f g := by
  rw [Palomar.tendsto_D_iff]
  simp only [coe_toD hg, coe_toD (hf _)]
  exact ⟨fun h => ⟨hf, hg, h⟩, fun h => h.2.2⟩

section Law

variable {Ω₁ : ℕ → Type*} [∀ k, MeasurableSpace (Ω₁ k)] {P₁ : ∀ k, Measure (Ω₁ k)}
  [∀ k, IsProbabilityMeasure (P₁ k)] {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
  [IsProbabilityMeasure P₂]

theorem convergesInLaw_path_iff {Y : ∀ k, Ω₁ k → I → ℝ} {Y' : Ω₂ → I → ℝ}
    (hY : ∀ k ω, IsCadlag (Y k ω)) (hY' : ∀ ω, IsCadlag (Y' ω)) :
    ConvergesInLaw SkorokhodConv P₁ Y P₂ Y' ↔
      TendstoInDistribution (fun k ω => toD (Y k ω)) atTop (fun ω => toD (Y' ω)) P₁ P₂ := by
  rw [← Palomar.convergesInLaw_iff (Conv := SkorokhodConv) (G := {f | IsCadlag f}) (π := toD)
    (ι := fun f => ⇑f) (fun f => ⟨f.isCadlag', toD_of_isCadlag f.isCadlag'⟩)
    (fun x y h => (tendsto_toD_iff h.1 h.2.1).2 h) (fun x y hx hy h => (tendsto_toD_iff hx hy).1 h)
    (fun k => ae_of_all _ (hY k)) (ae_of_all _ hY')]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-! ## Measured spaces -/

/-- A space in a given class. -/
def ofClass (M : MeasuredGHSpace.{0}) : MeasuredSpace :=
  .ofLib (Quotient.out M)

theorem toClass_ofClass (M : MeasuredGHSpace.{0}) : (ofClass M).toClass = M := by
  rw [ofClass, MeasuredSpace.toClass_ofLib]
  exact Quotient.out_eq M

theorem convergesInLaw_space_iff {Y : ∀ k, Ω₁ k → MeasuredSpace} {Y' : Ω₂ → MeasuredSpace} :
    ConvergesInLaw GHPConv P₁ Y P₂ Y' ↔
      TendstoInDistribution (fun k ω => (Y k ω).toClass) atTop (fun ω => (Y' ω).toClass) P₁ P₂ := by
  rw [← Palomar.convergesInLaw_iff (Conv := GHPConv) (G := univ) (π := MeasuredSpace.toClass)
    (ι := ofClass) (fun M => ⟨mem_univ _, toClass_ofClass M⟩)
    (fun x y h => ghpConv_iff.1 h) (fun x y _ _ h => ghpConv_iff.2 h)
    (fun k => ae_of_all _ fun _ => mem_univ _) (ae_of_all _ fun _ => mem_univ _)]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

end Law

/-! ## Maps -/

instance PointedMap.instFinite (n : ℕ) : Finite (PointedMap n) := by
  refine Finite.of_injective (β := Equiv.Perm (Fin (2 * n)) × Equiv.Perm (Fin (2 * n)) ×
    Fin (2 * n) × Set (Fin (2 * n)))
    (fun m => (m.edge, m.vertex, m.root, {d | cycleOf m.vertex d = m.point})) ?_
  rintro ⟨e, v, _, _, _, _, _, ρ, p⟩ ⟨e', v', _, _, _, _, _, ρ', p'⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, h⟩ := h
  obtain ⟨d, rfl⟩ := Quotient.exists_rep p
  have : d ∈ {d | cycleOf v d = p'} := h ▸ rfl
  obtain rfl : _ = p' := this
  rfl

/-- The map of the library. -/
def PointedMap.toLib {n : ℕ} : PointedMap n → LevyMaps.PointedMap n := (exists_toLib n).choose

theorem PointedMap.toLib_surjective {n : ℕ} : Function.Surjective (PointedMap.toLib (n := n)) :=
  (exists_toLib n).choose_spec.1

theorem PointedMap.toLib_eq_iff {n : ℕ} (m m' : PointedMap n) : m.toLib = m'.toLib ↔ SameMap m m' :=
  (exists_toLib n).choose_spec.2.1 m m'

theorem PointedMap.faceDegrees_toLib {n : ℕ} (m : PointedMap n) :
    LevyMaps.faceDegrees m.toLib = faceDegrees m := (exists_toLib n).choose_spec.2.2.1 m

theorem toClass_rescaledMap {n : ℕ} (r : ℝ) (hr : 0 < r) (m : PointedMap n) :
    (rescaledMap r hr m).toClass =
      MeasuredGHSpace.scale (√(2 * r))⁻¹ (by positivity) (LevyMaps.mapSpace m.toLib) :=
  (exists_toLib n).choose_spec.2.2.2 r hr m

instance instFiniteLibPointedMap (n : ℕ) : Finite (LevyMaps.PointedMap n) :=
  Finite.of_surjective _ PointedMap.toLib_surjective

instance instDiscretePointedMap (n : ℕ) : DiscreteMeasurableSpace (PointedMap n) := ⟨fun _ => trivial⟩

instance instDiscreteLibPointedMap (n : ℕ) : DiscreteMeasurableSpace (LevyMaps.PointedMap n) :=
  ⟨fun _ => trivial⟩

instance instDiscretePerm (n : ℕ) : DiscreteMeasurableSpace (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

section Maps

variable {n : ℕ} {μ : Measure (PointedMap n)}

theorem DependsOnFaceDegrees.toLib (hμ : DependsOnFaceDegrees μ) :
    LevyMaps.DependsOnFaceDegrees (μ.map PointedMap.toLib) := by
  intro x x' h
  obtain ⟨m, rfl⟩ := PointedMap.toLib_surjective x
  obtain ⟨m', rfl⟩ := PointedMap.toLib_surjective x'
  rw [PointedMap.faceDegrees_toLib, PointedMap.faceDegrees_toLib] at h
  rw [Measure.map_apply .of_discrete .of_discrete, Measure.map_apply .of_discrete .of_discrete]
  have hset (m : PointedMap n) : PointedMap.toLib ⁻¹' {m.toLib} = {m₁ | SameMap m₁ m} := by
    ext m₁
    exact PointedMap.toLib_eq_iff m₁ m
  rw [hset, hset]
  exact hμ m m' h

theorem codingBridge_eq (r : ℝ) (ω : PointedMap n × Equiv.Perm (Fin (n + 1))) :
    codingBridge r ω = ⇑(LevyMaps.bridgePath n r (LevyMaps.arrangedSteps ω.1.toLib ω.2)) := by
  have h : LevyMaps.codingSteps ω.1.toLib = codingSteps ω.1 := by
    rw [LevyMaps.codingSteps, PointedMap.faceDegrees_toLib, codingSteps]
  funext t
  change _ = ((∑ i ∈ _, (LevyMaps.codingSteps ω.1.toLib).toList.getD (ω.2 i) 0 : ℤ) : ℝ) / r
  rw [h]
  rfl

theorem isCadlag_codingBridge (r : ℝ) (ω : PointedMap n × Equiv.Perm (Fin (n + 1))) :
    IsCadlag (codingBridge r ω) := by
  rw [codingBridge_eq]
  exact (LevyMaps.bridgePath n r _).isCadlag'

theorem uniformOn_univ_eq {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α] :
    uniformOn (univ : Set α) = Measure.uniformOfFinset Finset.univ := by
  refine Measure.ext_of_singleton fun a => ?_
  rw [uniformOn_univ, Measure.count_singleton]
  simp

theorem coe_bridgePathLaw [IsProbabilityMeasure μ] (r : ℝ) :
    (LevyMaps.bridgePathLaw (μ.map PointedMap.toLib) r : Measure (D 1 ℝ)) =
      (μ.prod (uniformOn (univ : Set (Equiv.Perm (Fin (n + 1)))))).map
        fun ω => toD (codingBridge r ω) := by
  have hu : IsProbabilityMeasure (uniformOn (univ : Set (Equiv.Perm (Fin (n + 1))))) :=
    isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  change ((μ.map PointedMap.toLib).prod (Measure.uniformOfFinset Finset.univ)).map _ = _
  rw [← uniformOn_univ_eq]
  have h := Measure.map_prod_map μ (uniformOn (univ : Set (Equiv.Perm (Fin (n + 1)))))
    (f := PointedMap.toLib) (g := id) .of_discrete .of_discrete
  rw [Measure.map_id] at h
  rw [h, Measure.map_map .of_discrete .of_discrete]
  congr 1
  funext ω
  rw [toD_of_isCadlag (isCadlag_codingBridge r ω)]
  exact DFunLike.coe_injective (codingBridge_eq r ω).symm

theorem coe_rescaledMapLaw [IsProbabilityMeasure μ] (r : ℝ) (hr : 0 < r) :
    (LevyMaps.rescaledMapLaw (μ.map PointedMap.toLib) r hr : Measure MeasuredGHSpace.{0}) =
      μ.map fun m => (rescaledMap r hr m).toClass := by
  change (μ.map PointedMap.toLib).map _ = _
  rw [Measure.map_map .of_discrete .of_discrete]
  congr 1
  funext m
  exact (toClass_rescaledMap r hr m).symm

end Maps

end Transfer

/-- **Theorem 1.2.** The exponents satisfy `1 ≤ γ ≤ η ≤ 2`. Let `X` be a Lévy process satisfying the
standing assumptions `Admissible` and `HasIntegrableCharFun`, and let `M_k` be random rooted pointed
bipartite plane maps with `N_k` edges, `N_k` strictly increasing, satisfying (2.10), with laws `μ k`,
whose coding bridges, with increments in uniform random order, divided by `r_k → ∞`, converge in law to
the bridge `b` of `X` for the Skorokhod topology. From every subsequence one can extract a further one
along which the maps, with distances multiplied by `(2 r_k)^{-1/2}`, converge in law for the
Gromov–Hausdorff–Prokhorov topology. For every such limit `E`, almost surely, `E` has Hausdorff and lower
Minkowski dimension `2 γ`, and packing and upper Minkowski dimension `2 η`. -/
theorem levyMap_dimensions {P : Measure Ω} [IsProbabilityMeasure P]
    {T : LevyTriple} {X : ℝ≥0 → Ω → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure Q] {b : I → Ω' → ℝ} (hT : T.Admissible) (hX : IsLevyProcess T X P)
    (hint : HasIntegrableCharFun X P) (hb : IsBridge X P b Q)
    {N : ℕ → ℕ} (hN : StrictMono N) (μ : ∀ k, Measure (PointedMap (N k)))
    [∀ k, IsProbabilityMeasure (μ k)] (hμ : ∀ k, DependsOnFaceDegrees (μ k))
    {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (hr' : Tendsto r atTop atTop)
    (hB : ConvergesInLaw SkorokhodConv
      (fun k => (μ k).prod (uniformOn (univ : Set (Equiv.Perm (Fin (N k + 1))))))
      (fun k => codingBridge (r k)) Q (fun ω t => b t ω)) :
    (1 ≤ lowerIndex T.psi ∧ lowerIndex T.psi ≤ upperIndex T.psi ∧ upperIndex T.psi ≤ 2) ∧
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ E : I → MeasuredSpace,
      ConvergesInLaw GHPConv (fun j => μ (φ (χ j)))
        (fun j => rescaledMap (r (φ (χ j))) (hr (φ (χ j)))) volume E) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ {Ω₀ : Type*} [MeasurableSpace Ω₀] (P₀ : Measure Ω₀)
      [IsProbabilityMeasure P₀] (E : Ω₀ → MeasuredSpace),
      ConvergesInLaw GHPConv (fun j => μ (φ j)) (fun j => rescaledMap (r (φ j)) (hr (φ j))) P₀ E →
        ∀ᵐ ω ∂P₀, (dimH (univ : Set (E ω).carrier) : EReal) = (2 * lowerIndex T.psi : ℝ) ∧
          lowerMinkowskiDim (univ : Set (E ω).carrier) = (2 * lowerIndex T.psi : ℝ) ∧
          packingDim (univ : Set (E ω).carrier) = (2 * upperIndex T.psi : ℝ) ∧
          upperMinkowskiDim (univ : Set (E ω).carrier) = (2 * upperIndex T.psi : ℝ) := by
  have hX' := hX.toLib
  have hb' := hb.toLib hX
  have hindex := LevyMaps.index_bounds hT.toLib
  rw [LevyTriple.psi_toLib, lowerIndex_eq, upperIndex_eq] at hindex
  have hu (k : ℕ) : IsProbabilityMeasure (uniformOn (univ : Set (Equiv.Perm (Fin (N k + 1))))) :=
    isProbabilityMeasure_uniformOn finite_univ univ_nonempty
  let Q' : ProbabilityMeasure (BGW.Skorokhod.D 1 ℝ) := ⟨Q.map hb.path, inferInstance⟩
  have hB' : Tendsto (fun k => LevyMaps.bridgePathLaw ((μ k).map PointedMap.toLib) (r k)) atTop
      (𝓝 Q') := by
    have h := ((convergesInLaw_path_iff (fun k => isCadlag_codingBridge (r k)) hb.cadlag).1 hB).tendsto
    have hQ' : Q' = ⟨Q.map fun ω => toD fun t => b t ω, inferInstance⟩ := by
      refine Subtype.ext (congrArg (fun F => Q.map F) ?_)
      funext ω
      exact (toD_of_isCadlag (hb.cadlag ω)).symm
    rw [hQ']
    exact h.congr fun k => Subtype.ext (coe_bridgePathLaw (r k)).symm
  refine ⟨hindex, fun φ hφ => ?_, fun φ hφ Ω₀ _ P₀ _ E hE => ?_⟩
  · obtain ⟨χ, ν, hχ, hν⟩ := LevyMaps.exists_subseq_tendsto_rescaledMapLaw hT.toLib hX' hint
      (Q := Q') hb' hN (fun k => (μ k).map PointedMap.toLib) (fun k => (hμ k).toLib) hr hr' hB' hφ
    have : Nonempty BGW.MetricMeasure.MeasuredGHSpace.{0} :=
      nonempty_of_isProbabilityMeasure (ν : Measure BGW.MetricMeasure.MeasuredGHSpace.{0})
    obtain ⟨f, hf, hfν⟩ := (ν : Measure BGW.MetricMeasure.MeasuredGHSpace.{0}).exists_measurable_map_eq
    refine ⟨χ, hχ, fun t => ofClass (f t), convergesInLaw_space_iff.2 ⟨fun j => .of_discrete, ?_, ?_⟩⟩
    · simpa only [toClass_ofClass] using hf.aemeasurable
    · have hν' : ν = ⟨volume.map fun t => (ofClass (f t)).toClass, inferInstance⟩ :=
        Subtype.ext (by simp only [toClass_ofClass]; exact hfν.symm)
      rw [hν'] at hν
      exact hν.congr fun j => Subtype.ext (coe_rescaledMapLaw _ _)
  · have h := convergesInLaw_space_iff.1 hE
    have hν : Tendsto (fun j => LevyMaps.rescaledMapLaw ((μ (φ j)).map PointedMap.toLib) (r (φ j))
        (hr (φ j))) atTop (𝓝 ⟨P₀.map fun ω => (E ω).toClass, inferInstance⟩) :=
      h.tendsto.congr fun j => Subtype.ext (coe_rescaledMapLaw _ _).symm
    have hdim := ae_of_ae_map h.aemeasurable_limit
      (LevyMaps.levyMap_dimensions hT.toLib hX' hint (Q := Q') hb' hN
        (fun k => (μ k).map PointedMap.toLib)
        (fun k => (hμ k).toLib) hr hr' hB' hφ hν)
    filter_upwards [hdim] with ω hω
    exact hω (E ω).toLib rfl

end LevyMaps.Challenge12
