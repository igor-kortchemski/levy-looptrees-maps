module

public import LevyMaps.Palomar.ConvergenceInLaw
public import LevyMaps.Palomar.Labels62
public import LevyMaps.Palomar.Looptree62
public import LevyMaps.Palomar.SkorokhodConv
public import LevyMaps.Statements.Theorem11
public import LevyMaps.Statements.Theorem62

/-!
# Theorem 6.2 with Mathlib only: deduction from the library

The definitions of the statement are in `LevyMaps.Palomar.Definitions62`.
-/

@[expose] public section

noncomputable section

namespace LevyMaps.Challenge62

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal unitInterval Classical

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ## Lévy processes, bridges and excursions -/

section Transfer

open BGW.Skorokhod BGW.MetricMeasure

/-- The same characteristics, for the library. -/
def LevyTriple.toLib (T : LevyTriple) : LevyMaps.LevyTriple := ⟨T.d, T.β, T.π⟩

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

variable {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} {b : I → Ω' → ℝ} {x : ℝ}

/-- The bridge as a random element of `D 1 ℝ`. -/
def IsBridge.path (hb : IsBridge X P x b Q) (ω : Ω') : D 1 ℝ := ⟨fun t => b t ω, hb.cadlag ω⟩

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

theorem IsBridge.measurable_path (hb : IsBridge X P x b Q) : Measurable hb.path :=
  measurable_of_eval zero_le_one hb.measurable

theorem IsBridge.toLib [IsProbabilityMeasure Q] (hX : IsLevyProcess T X P)
    (hb : IsBridge X P x b Q) : LevyMaps.IsBridgeLawTo hX.path P x (Q.map hb.path) where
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

theorem _root_.LevyMaps.IsBridgeLawTo.isBridgeLaw {X : Ω → DLoc} {Q : Measure (D 1 ℝ)}
    (h : LevyMaps.IsBridgeLawTo X P 0 Q) : LevyMaps.IsBridgeLaw X P Q :=
  ⟨h.isProbabilityMeasure, h.terminal, by simpa only [zero_sub] using h.prefix_law⟩

theorem minTime_coe (g : D 1 ℝ) : minTime g = vervaatTime g := by
  have h : IsLeast {t | min (Function.leftLim g t) (g t) = ⨅ s, g s} (vervaatTime g) :=
    ⟨min_leftLim_vervaatTime g, fun _ ht => vervaatTime_le g ht⟩
  exact h.csInf_eq

theorem vervaat_coe (g : D 1 ℝ) (h0 : g 0 = 0) (h1 : g 1 = 0) :
    vervaat g = vervaatD g := by
  funext t
  change _ = if (vervaatTime g : ℝ) + t ≤ 1 then _ else _ + g 1 - _ - g 0
  rw [vervaat, minTime_coe, h0, h1, add_zero, sub_zero]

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

/-- A function as an element of `C(I, ℝ)`, which is `0` if the function is not continuous. -/
def toC (z : I → ℝ) : C(I, ℝ) := if h : Continuous z then ⟨z, h⟩ else 0

theorem coe_toC {z : I → ℝ} (h : Continuous z) : ⇑(toC z) = z := by
  rw [toC, dite_eq_left h]
  rfl

theorem tendsto_toC_iff {z : ℕ → I → ℝ} {z' : I → ℝ} (hz : ∀ k, Continuous (z k)) (hz' : Continuous z') :
    Tendsto (fun k => toC (z k)) atTop (𝓝 (toC z')) ↔ TendstoUniformly z z' atTop := by
  rw [ContinuousMap.tendsto_iff_tendstoUniformly]
  simp only [coe_toC hz', coe_toC (hz _)]

/-! ## Measured spaces and triples -/

/-- A space in a given class. -/
def ofClass (M : MeasuredGHSpace.{0}) : MeasuredSpace :=
  .ofLib (Quotient.out M)

theorem toClass_ofClass (M : MeasuredGHSpace.{0}) : (ofClass M).toClass = M := by
  rw [ofClass, MeasuredSpace.toClass_ofLib]
  exact Quotient.out_eq M

/-- A triple as an element of the space of the library. -/
def toTriple (w : (I → ℝ) × MeasuredSpace × (I → ℝ)) : D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ) :=
  (toD w.1, w.2.1.toClass, toC w.2.2)

theorem tendsto_toTriple_iff {w : ℕ → (I → ℝ) × MeasuredSpace × (I → ℝ)}
    {w' : (I → ℝ) × MeasuredSpace × (I → ℝ)} (hw : ∀ k, IsCadlag (w k).1 ∧ Continuous (w k).2.2)
    (hw' : IsCadlag w'.1 ∧ Continuous w'.2.2) :
    Tendsto (fun k => toTriple (w k)) atTop (𝓝 (toTriple w')) ↔ TripleConv w w' := by
  unfold toTriple
  rw [Prod.tendsto_iff, Prod.tendsto_iff]
  simp only
  rw [tendsto_toD_iff (fun k => (hw k).1) hw'.1, ← ghpConv_iff,
    tendsto_toC_iff (fun k => (hw k).2) hw'.2]
  exact ⟨fun h => ⟨h.1, h.2.1, fun k => (hw k).2, h.2.2⟩, fun h => ⟨h.1, h.2.1, h.2.2.2⟩⟩

section Law

variable {Ω₁ : ℕ → Type*} [∀ k, MeasurableSpace (Ω₁ k)] {P₁ : ∀ k, Measure (Ω₁ k)}
  [∀ k, IsProbabilityMeasure (P₁ k)] {Ω₂ : Type*} [MeasurableSpace Ω₂] {P₂ : Measure Ω₂}
  [IsProbabilityMeasure P₂]

theorem convergesInLaw_triple_iff {W : ∀ k, Ω₁ k → (I → ℝ) × MeasuredSpace × (I → ℝ)}
    {W' : Ω₂ → (I → ℝ) × MeasuredSpace × (I → ℝ)}
    (hW : ∀ k ω, IsCadlag (W k ω).1 ∧ Continuous (W k ω).2.2)
    (hW' : ∀ ω, IsCadlag (W' ω).1 ∧ Continuous (W' ω).2.2) :
    ConvergesInLaw TripleConv P₁ W P₂ W' ↔
      TendstoInDistribution (fun k ω => toTriple (W k ω)) atTop (fun ω => toTriple (W' ω)) P₁ P₂ := by
  rw [← Palomar.convergesInLaw_iff (Conv := TripleConv)
    (G := {w | IsCadlag w.1 ∧ Continuous w.2.2}) (π := toTriple)
    (ι := fun p => (⇑p.1, ofClass p.2.1, ⇑p.2.2))
    (fun p => ⟨⟨p.1.isCadlag', p.2.2.continuous⟩, Prod.ext (toD_of_isCadlag p.1.isCadlag')
      (Prod.ext (toClass_ofClass _) (DFunLike.coe_injective (coe_toC p.2.2.continuous)))⟩)
    (fun x y h => (tendsto_toTriple_iff (fun k => ⟨h.1.1 k, h.2.2.1 k⟩)
      ⟨h.1.2.1, h.2.2.2.continuous (Frequently.of_forall h.2.2.1)⟩).2 h)
    (fun x y hx hy h => (tendsto_toTriple_iff hx hy).1 h)
    (fun k => ae_of_all _ (hW k)) (ae_of_all _ hW')]
  exact ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

end Law

/-! ## The labelled looptree of a random path -/

section Labelled

variable {P : Measure Ω} [IsProbabilityMeasure P]

/-- The conditional characteristic functions of the labels make sense only for a measurable path. -/
theorem IsLabelProcess.comap_le {a : ℝ} {Y z : Ω → I → ℝ} (h : IsLabelProcess P a Y z) :
    MeasurableSpace.comap Y inferInstance ≤ (inferInstance : MeasurableSpace Ω) := by
  by_contra hle
  have h0 := h.condExp_eq 0 Fin.elim0 Fin.elim0
  rw [condExp_of_not_le hle] at h0
  obtain ⟨ω, hω⟩ := h0.exists
  simp at hω

/-- The law `Q` of a path has almost surely a looptree of parameter `1/2`, and labels of parameter `1/3`. -/
def HasSpec (Q : Measure (D 1 ℝ)) : Prop :=
  (∀ᵐ f ∂Q, (pathLoopPseudometric (1 / 2) f).distance = pathLoopDist (1 / 2) f) ∧
    ∃ L : Measure (D 1 ℝ × C(I, ℝ)), LevyMaps.IsLabelledLaw (1 / 3) Q L

theorem isProbabilityMeasure_of_isLabelledLaw {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : LevyMaps.IsLabelledLaw a Q L) : IsProbabilityMeasure L := by
  obtain ⟨κ, hκ, rfl, -⟩ := hL
  infer_instance

theorem map_fst_of_isLabelledLaw {a : ℝ} {Q : Measure (D 1 ℝ)} [IsProbabilityMeasure Q]
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : LevyMaps.IsLabelledLaw a Q L) : L.map Prod.fst = Q := by
  obtain ⟨κ, hκ, rfl, -⟩ := hL
  exact Measure.fst_compProd Q κ

theorem measurable_coe_D : Measurable fun (f : D 1 ℝ) (t : I) => f t :=
  Measurable.of_eval fun t => BGW.Skorokhod.measurable_eval t

variable {y : Ω → D 1 ℝ} {Y : Ω → I → ℝ}

theorem hasLabelledLooptree (hy : Measurable y) (hY : Y =ᵐ[P] fun ω => ⇑(y ω))
    (hs : HasSpec (P.map y)) : HasLabelledLooptree P Y := by
  obtain ⟨hd, L, hL⟩ := hs
  have hLp := isProbabilityMeasure_of_isLabelledLaw hL
  have hfst := map_fst_of_isLabelledLaw hL
  let E : D 1 ℝ → MeasuredSpace := fun f =>
    if h : (pathLoopPseudometric (1 / 2) f).distance = pathLoopDist (1 / 2) f then
      (exists_isLooptree h).choose
    else ofClass (measuredPathLooptree (1 / 2) f)
  refine ⟨D 1 ℝ × C(I, ℝ), inferInstance, L, fun p => (⇑p.1, E p.1, ⇑p.2), hLp,
    fun p => p.1.isCadlag', ⟨(measurable_coe_D.comp measurable_fst).aemeasurable,
      (measurable_coe_D.comp hy).aemeasurable.congr hY.symm, ?_⟩, ?_,
    isLabelProcess_of_isLabelledLaw hL⟩
  · rw [Measure.map_congr hY]
    change L.map ((fun (f : D 1 ℝ) (t : I) => f t) ∘ Prod.fst) =
      P.map ((fun (f : D 1 ℝ) (t : I) => f t) ∘ y)
    rw [← Measure.map_map measurable_coe_D measurable_fst, ← Measure.map_map measurable_coe_D hy, hfst]
  · rw [← hfst] at hd
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hd] with p hp
    simp only [E]
    rw [dite_eq_left hp]
    exact (exists_isLooptree hp).choose_spec

/-- The path of a labelled looptree, its class and its labels have the law of the library. -/
theorem IsLabelledLooptree.map_eq (hy : Measurable y) (hY : Y =ᵐ[P] fun ω => ⇑(y ω))
    (hd : ∀ᵐ f ∂P.map y, (pathLoopPseudometric (1 / 2) f).distance = pathLoopDist (1 / 2) f)
    {L : Measure (D 1 ℝ × C(I, ℝ))} (hL : LevyMaps.IsLabelledLaw (1 / 3) (P.map y) L)
    {Ω₁ : Type*} [MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {W : Ω₁ → (I → ℝ) × MeasuredSpace × (I → ℝ)} (hW : IsLabelledLooptree P Y P₁ W) :
    ∃ u : Ω₁ → D 1 ℝ × C(I, ℝ), Measurable u ∧ P₁.map u = L ∧
      (fun ω => toTriple (W ω)) =ᵐ[P₁] fun ω => LevyMaps.labelledLooptree (u ω) := by
  have hLp := isProbabilityMeasure_of_isLabelledLaw hL
  obtain ⟨hc, hid, hloop, hz⟩ := hW
  let y₁ : Ω₁ → D 1 ℝ := fun ω => ⟨(W ω).1, hc ω⟩
  let z : Ω₁ → C(I, ℝ) := fun ω => ⟨(W ω).2.2, hz.continuous ω⟩
  have hy₁ : Measurable y₁ := measurable_of_eval zero_le_one fun t =>
    (measurable_pi_apply t).comp (Measurable.of_comap_le hz.comap_le)
  have hlaw : P₁.map y₁ = P.map y := by
    refine ext_of_map_eval zero_le_one (J := I) id measurable_coe_D (fun f t => rfl) ?_
    rw [Measure.map_map measurable_coe_D hy₁, Measure.map_map measurable_coe_D hy]
    exact hid.map_eq.trans (Measure.map_congr hY)
  have hz₁ : Measurable z := ContinuousMap.measurable_iff_eval.2 fun t => hz.measurable t
  rw [← hlaw] at hd hL
  refine ⟨fun ω => (y₁ ω, z ω), hy₁.prodMk hz₁, map_eq_of_isLabelProcess hy₁ hz hL, ?_⟩
  filter_upwards [hloop, ae_of_ae_map hy₁.aemeasurable hd] with ω hω hdω
  refine Prod.ext (toD_of_isCadlag (hc ω)) (Prod.ext ?_ (DFunLike.coe_injective (coe_toC (hz.continuous ω))))
  exact IsLooptree.toClass_eq (f := y₁ ω) hω hdω

end Labelled

theorem labelledLooptreesConverge_of_lib {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] {y : ∀ k, Ω k → D 1 ℝ} {y' : Ω' → D 1 ℝ}
    {Y : ∀ k, Ω k → I → ℝ} {Y' : Ω' → I → ℝ} (hy : ∀ k, Measurable (y k)) (hy' : Measurable y')
    (hY : ∀ k, Y k =ᵐ[P k] fun ω => ⇑(y k ω)) (hY' : Y' =ᵐ[P'] fun ω => ⇑(y' ω))
    (hs : ∀ k, HasSpec ((P k).map (y k))) (hs' : HasSpec (P'.map y'))
    (h : LevyMaps.LabelledLooptreesConverge atTop (fun k => (P k).map (y k)) (P'.map y')) :
    LabelledLooptreesConverge P Y P' Y' := by
  refine ⟨fun k => hasLabelledLooptree (hy k) (hY k) (hs k), hasLabelledLooptree hy' hY' hs', ?_⟩
  intro Ω₁ _ P₁ _ W Ω₁' _ P₁' _ W' hW hW'
  choose hd L hL using hs
  obtain ⟨hd', L', hL'⟩ := hs'
  have hLp (k : ℕ) := isProbabilityMeasure_of_isLabelledLaw (hL k)
  have hLp' := isProbabilityMeasure_of_isLabelledLaw hL'
  have hc := h L L' hL hL'
  choose u hu huL huW using fun k => (hW k).map_eq (hy k) (hY k) (hd k) (hL k)
  obtain ⟨u', hu', huL', huW'⟩ := hW'.map_eq hy' hY' hd' hL'
  rw [convergesInLaw_triple_iff (fun k ω => ⟨(hW k).1 ω, (hW k).2.2.2.continuous ω⟩)
    fun ω => ⟨hW'.1 ω, hW'.2.2.2.continuous ω⟩]
  have hm (k : ℕ) : AEMeasurable LevyMaps.labelledLooptree ((P₁ k).map (u k)) := by
    rw [huL k]
    exact hc.forall_aemeasurable k
  have hm' : AEMeasurable LevyMaps.labelledLooptree (P₁'.map u') := by
    rw [huL']
    exact hc.aemeasurable_limit
  refine ⟨fun k => ((hm k).comp_measurable (hu k)).congr (huW k).symm,
    (hm'.comp_measurable hu').congr huW'.symm, ?_⟩
  have hlim : (⟨L'.map LevyMaps.labelledLooptree, inferInstance⟩ :
      ProbabilityMeasure (D 1 ℝ × MeasuredGHSpace.{0} × C(I, ℝ))) =
      ⟨P₁'.map fun ω => toTriple (W' ω), inferInstance⟩ := by
    refine Subtype.ext ?_
    change L'.map _ = P₁'.map _
    rw [Measure.map_congr huW', ← huL', AEMeasurable.map_map_of_aemeasurable hm' hu'.aemeasurable]
    rfl
  have ht := hc.tendsto
  rw [hlim] at ht
  refine ht.congr fun k => Subtype.ext ?_
  change (L k).map _ = (P₁ k).map _
  rw [Measure.map_congr (huW k), ← huL k,
    AEMeasurable.map_map_of_aemeasurable (hm k) (hu k).aemeasurable]
  rfl

theorem hasSpec {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple} {X : ℝ≥0 → Ω → ℝ}
    (hT : T.Admissible) (hX : IsLevyProcess T X P) (hint : HasIntegrableCharFun X P)
    {Q : Measure (D 1 ℝ)}
    (hQ : Q = P.map (fun ω => DLoc.restrict 1 (hX.path ω)) ∨
      (∃ x, LevyMaps.IsBridgeLawTo hX.path P x Q) ∨
        ∃ Q₀, LevyMaps.IsBridgeLaw hX.path P Q₀ ∧ Q = Q₀.map vervaatD) : HasSpec Q := by
  obtain ⟨h1, h2⟩ := LevyMaps.labelledLooptree_spec hT.toLib hX.toLib hint hQ
  exact ⟨h1.mono fun f hf => hf.2 (1 / 2) (by norm_num), h2.exists⟩

theorem IsBridge.vervaat_ae_eq {P : Measure Ω} [IsProbabilityMeasure P] {T : LevyTriple}
    {X : ℝ≥0 → Ω → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {b : I → Ω' → ℝ} (hX : IsLevyProcess T X P) (hb : IsBridge X P 0 b Q) :
    (fun ω => vervaat fun t => b t ω) =ᵐ[Q] fun ω => ⇑(vervaatD (hb.path ω)) := by
  filter_upwards [hb.terminal, ae_of_ae_map hb.measurable_path.aemeasurable
    ((hb.toLib hX).isBridgeLaw.ae_zero hX.toLib)] with ω h1 h0
  exact vervaat_coe (hb.path ω) h0 h1

end Transfer

/-- **Theorem 6.2.** Suppose that for every `t > 0` the transition densities of the Lévy processes `X k` at
time `t` converge uniformly to that of `X'`. Then the path, its looptree `Loop^{1/2}` and its labels `Z^{1/3}`
converge jointly in law, for the Skorokhod, Gromov–Hausdorff–Prokhorov and uniform topologies: for the
processes on `[0,1]`, for their bridges from `0` to any fixed `x`, and for their excursions, the Vervaat
transforms of their bridges from `0` to `0`. The bridges are given, on arbitrary probability spaces. The
processes satisfy the standing assumptions `Admissible` and `HasIntegrableCharFun`. -/
theorem labelledLooptrees_converge {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (P k)] {T : ℕ → LevyTriple}
    {X : ∀ k, ℝ≥0 → Ω k → ℝ} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {T' : LevyTriple} {X' : ℝ≥0 → Ω' → ℝ}
    (hT : ∀ k, (T k).Admissible) (hX : ∀ k, IsLevyProcess (T k) (X k) (P k))
    (hint : ∀ k, HasIntegrableCharFun (X k) (P k)) (hT' : T'.Admissible)
    (hX' : IsLevyProcess T' X' P') (hint' : HasIntegrableCharFun X' P')
    (hconv : ∀ t : ℝ≥0, 0 < t →
      TendstoUniformly (fun k => transitionDensity (X k) (P k) t) (transitionDensity X' P' t) atTop) :
    LabelledLooptreesConverge P (fun k ω t => X k (unitInterval.toNNReal t) ω)
      P' (fun ω t => X' (unitInterval.toNNReal t) ω) ∧
    ∀ {Ω₁ : ℕ → Type*} [∀ k, MeasurableSpace (Ω₁ k)] (Q : ∀ k, Measure (Ω₁ k))
      [∀ k, IsProbabilityMeasure (Q k)] (b : ∀ k, I → Ω₁ k → ℝ) {Ω₁' : Type*} [MeasurableSpace Ω₁']
      (Q' : Measure Ω₁') [IsProbabilityMeasure Q'] (b' : I → Ω₁' → ℝ) (x : ℝ),
      (∀ k, IsBridge (X k) (P k) x (b k) (Q k)) → IsBridge X' P' x b' Q' →
        LabelledLooptreesConverge Q (fun k ω t => b k t ω) Q' (fun ω t => b' t ω) ∧
        (x = 0 → LabelledLooptreesConverge Q (fun k ω => vervaat fun t => b k t ω)
          Q' (fun ω => vervaat fun t => b' t ω)) := by
  obtain ⟨h1, h2, h3⟩ := LevyMaps.labelledLooptrees_converge (l := atTop) (fun k => (hT k).toLib)
    (fun k => (hX k).toLib) hint hT'.toLib hX'.toLib hint' hconv
  refine ⟨?_, ?_⟩
  · refine labelledLooptreesConverge_of_lib
      (y := fun k ω => BGW.Skorokhod.DLoc.restrict 1 ((hX k).path ω))
      (y' := fun ω => BGW.Skorokhod.DLoc.restrict 1 (hX'.path ω))
      (fun k => (BGW.Skorokhod.DLoc.measurable_restrict 1).comp (hX k).measurable_path)
      ((BGW.Skorokhod.DLoc.measurable_restrict 1).comp hX'.measurable_path)
      (fun k => ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω => rfl)
      (fun k => hasSpec (hT k) (hX k) (hint k) (Or.inl rfl)) (hasSpec hT' hX' hint' (Or.inl rfl)) h1
  · intro Ω₁ _ Q _ b Ω₁' _ Q' _ b' x hb hb'
    refine ⟨?_, ?_⟩
    · exact labelledLooptreesConverge_of_lib (y := fun k => (hb k).path) (y' := hb'.path)
        (fun k => (hb k).measurable_path) hb'.measurable_path
        (fun k => ae_of_all _ fun ω => rfl) (ae_of_all _ fun ω => rfl)
        (fun k => hasSpec (hT k) (hX k) (hint k) (Or.inr (Or.inl ⟨x, (hb k).toLib (hX k)⟩)))
        (hasSpec hT' hX' hint' (Or.inr (Or.inl ⟨x, hb'.toLib hX'⟩)))
        (h2 x _ _ (fun k => (hb k).toLib (hX k)) (hb'.toLib hX'))
    · rintro rfl
      have hv := BGW.Skorokhod.measurable_vervaatD
      have hm (k : ℕ) := Measure.map_map hv (hb k).measurable_path (μ := Q k)
      have hm' := Measure.map_map hv hb'.measurable_path (μ := Q')
      have hB (k : ℕ) := ((hb k).toLib (hX k)).isBridgeLaw
      have hB' := (hb'.toLib hX').isBridgeLaw
      have hc := h3 _ _ hB hB'
      simp only [hm, hm'] at hc
      exact labelledLooptreesConverge_of_lib
        (fun k => hv.comp (hb k).measurable_path) (hv.comp hb'.measurable_path)
        (fun k => (hb k).vervaat_ae_eq (hX k)) (hb'.vervaat_ae_eq hX')
        (fun k => hasSpec (hT k) (hX k) (hint k) (Or.inr (Or.inr ⟨_, hB k, (hm k).symm⟩)))
        (hasSpec hT' hX' hint' (Or.inr (Or.inr ⟨_, hB', hm'.symm⟩))) hc

end LevyMaps.Challenge62
