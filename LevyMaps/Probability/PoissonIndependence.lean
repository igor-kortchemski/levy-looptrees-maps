module

public import BGW.Probability.PoissonRandomMeasure
public import Mathlib.Probability.IdentDistrib

/-!
# Independence and uniqueness in law of Poisson random measures
-/

set_option autoImplicit false

@[expose] public section

noncomputable section

namespace LevyMaps

open Set Filter Topology MeasureTheory ProbabilityTheory BGW.Probability
open scoped ENNReal NNReal BigOperators

variable {Ω Ω' M M' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace M] [MeasurableSpace M']
  {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P'] {ξ : Ω → Measure M}
  {ξ' : Ω' → Measure M} {η : Measure M}

private noncomputable def listCount {X : Type*} (A : Set X) (points : List X) : ℕ := by
  classical
  exact (points.filter (fun x => decide (x ∈ A))).length

private lemma list_dirac_mass {X : Type*} [MeasurableSpace X]
    (points : List X) {A : Set X} (hA : MeasurableSet A) :
    (points.map Measure.dirac).sum A = listCount A points := by
  classical
  induction points with
  | nil => simp [listCount]
  | cons a points ih =>
    by_cases ha : a ∈ A <;>
      simp [Measure.add_apply, Measure.dirac_apply' _ hA, ha, ih, listCount, Nat.cast_add,
        add_comm]

private noncomputable def prmCount {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (A : Set X) : ℕ :=
  ⌊ENNReal.toNNReal (μ A)⌋₊

private lemma prmCount_measurable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ξ : Ω → Measure X} (hξ : Measurable ξ) {A : Set X}
    (hA : MeasurableSet A) : Measurable (fun ω => prmCount (ξ ω) A) :=
  ((Measure.measurable_coe hA).comp hξ).ennreal_toNNReal.nat_floor

private lemma ae_natCount_cast {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {ξ : Ω → Measure X} {η : Measure X}
    (hξ : IsPoissonRandomMeasure P ξ η) {A : Set X} (hA : MeasurableSet A)
    (hfin : η A < ⊤) : ∀ᵐ ω ∂P, (prmCount (ξ ω) A : ℝ≥0∞) = ξ ω A := by
  filter_upwards [hξ.counting A hA hfin] with ω hω
  obtain ⟨points, hpoints⟩ := hω
  have hmass := congrArg (fun μ : Measure X => μ A) hpoints
  rw [Measure.restrict_apply hA, Set.inter_self, list_dirac_mass _ hA] at hmass
  rw [prmCount, hmass]
  simp

private lemma measurable_restrict_measure {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {ξ : Ω → Measure X} (hξ : Measurable ξ) {A : Set X} (hA : MeasurableSet A) :
    Measurable (fun ω => (ξ ω).restrict A) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp only [Measure.restrict_apply' hA]
  exact (Measure.measurable_coe (hB.inter hA)).comp hξ

private abbrev AtomIndex (ι : Type*) [Fintype ι] := {b : ι → Bool // ∃ i, b i}

private noncomputable instance poissonIndependenceAtomIndexFintype {ι : Type*} [Fintype ι] :
    Fintype (AtomIndex ι) := by
  classical
  exact Subtype.fintype _

private noncomputable def atom {X : Type*} {ι : Type*} [Fintype ι]
    (C : ι → Set X) (b : AtomIndex ι) : Set X :=
  ⋂ i, if b.1 i then C i else (C i)ᶜ

private lemma measurableSet_atom {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    {C : ι → Set X} (hC : ∀ i, MeasurableSet (C i)) (b : AtomIndex ι) :
    MeasurableSet (atom C b) := by
  apply MeasurableSet.iInter
  intro i
  by_cases hi : b.1 i <;> simp [hi, hC i, (hC i).compl]

private lemma atom_disjoint {X : Type*} {ι : Type*} [Fintype ι] {C : ι → Set X} :
    Pairwise (Function.onFun Disjoint (atom C)) := by
  intro b c hbc
  change Disjoint (atom C b) (atom C c)
  rw [Set.disjoint_left]
  intro x hb hc
  apply hbc
  apply Subtype.ext
  funext i
  have hbi := Set.mem_iInter.mp hb i
  have hci := Set.mem_iInter.mp hc i
  by_cases h1 : b.1 i <;> by_cases h2 : c.1 i <;> simp_all [atom]

private lemma atom_subset {X : Type*} {ι : Type*} [Fintype ι] {C : ι → Set X}
    (b : AtomIndex ι) {i : ι} (hi : b.1 i = true) : atom C b ⊆ C i := by
  intro x hx
  have hxi := Set.mem_iInter.mp hx i
  simpa [atom, hi] using hxi

private lemma atom_lt_top {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]
    {C : ι → Set X} {η : Measure X} (hfin : ∀ i, η (C i) < ⊤) (b : AtomIndex ι) :
    η (atom C b) < ⊤ := by
  obtain ⟨i, hi⟩ := b.2
  apply (measure_mono (atom_subset b hi)).trans_lt (hfin i)

private lemma atom_union {X : Type*} {ι : Type*} [Fintype ι] (C : ι → Set X) (i : ι) :
    C i = ⋃ b ∈ Finset.univ.filter (fun b : AtomIndex ι => b.1 i), atom C b := by
  classical
  ext x
  constructor
  · intro hx
    let b : ι → Bool := fun j => decide (x ∈ C j)
    have hb : ∃ j, b j := ⟨i, by simp [b, hx]⟩
    let b' : AtomIndex ι := ⟨b, hb⟩
    apply Set.mem_iUnion_of_mem b'
    apply Set.mem_iUnion_of_mem (show b' ∈ Finset.univ.filter (fun b : AtomIndex ι => b.1 i) by
      simp [b', b, hx])
    simp only [atom, Set.mem_iInter]
    intro j
    by_cases h : x ∈ C j <;> simp [b', b, h]
  · intro hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨b, hb, hx⟩ := hx
    have hbi : b.1 i := (Finset.mem_filter.mp hb).2
    have hi := Set.mem_iInter.mp hx i
    simpa [atom, hbi] using hi

private noncomputable def atomSum {ι : Type*} [Fintype ι] (q : AtomIndex ι → ℕ) (i : ι) : ℕ :=
  ∑ b ∈ Finset.univ.filter (fun b : AtomIndex ι => b.1 i), q b

private lemma measurable_atomSum {ι : Type*} [Fintype ι] :
    Measurable (atomSum (ι := ι)) := by
  apply measurable_pi_iff.mpr
  intro i
  exact Finset.measurable_sum _ fun b _ => measurable_pi_apply b

private lemma ae_atomSum {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {ξ : Ω → Measure X} {η : Measure X}
    (hξ : IsPoissonRandomMeasure P ξ η) {ι : Type*} [Fintype ι]
    (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i)) (hfin : ∀ i, η (C i) < ⊤) :
    ∀ᵐ ω ∂P, ∀ i,
      prmCount (ξ ω) (C i) = atomSum (fun b => prmCount (ξ ω) (atom C b)) i := by
  have hca : ∀ᵐ ω ∂P, ∀ i, (prmCount (ξ ω) (C i) : ℝ≥0∞) = ξ ω (C i) :=
    ae_all_iff.2 fun i => ae_natCount_cast hξ (hC i) (hfin i)
  have hcb : ∀ᵐ ω ∂P, ∀ b : AtomIndex ι,
      (prmCount (ξ ω) (atom C b) : ℝ≥0∞) = ξ ω (atom C b) :=
    ae_all_iff.2 fun b => ae_natCount_cast hξ (measurableSet_atom hC b) (atom_lt_top hfin b)
  filter_upwards [hca, hcb] with ω ha hb
  intro i
  apply Nat.cast_injective (R := ℝ≥0∞)
  rw [ha i, atom_union C i]
  rw [measure_biUnion_finset]
  · simp only [atomSum, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [hb b]
  · intro b _ c _ hbc
    exact atom_disjoint hbc
  · intro b _
    exact measurableSet_atom hC b

private lemma map_prmCount_arbitrary {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {ξ : Ω → Measure X} {η : Measure X}
    (hξ : IsPoissonRandomMeasure P ξ η) {ι : Type*} [Fintype ι]
    (C : ι → Set X) (hC : ∀ i, MeasurableSet (C i)) (hfin : ∀ i, η (C i) < ⊤) :
    P.map (fun ω i => prmCount (ξ ω) (C i)) =
      (Measure.pi (fun b : AtomIndex ι => poissonMeasure (η (atom C b)).toNNReal)).map atomSum := by
  classical
  have hvec : Measurable (fun ω (b : AtomIndex ι) => prmCount (ξ ω) (atom C b)) := by
    apply measurable_pi_iff.mpr
    intro b
    exact prmCount_measurable hξ.measurable (measurableSet_atom hC b)
  let e : Fin (Fintype.card (AtomIndex ι)) ≃ AtomIndex ι := (Fintype.equivFin _).symm
  have hi₀ := hξ.indep (Fintype.card (AtomIndex ι)) (fun j => atom C (e j))
    (fun j => measurableSet_atom hC (e j)) (fun j => atom_lt_top hfin (e j))
    (fun _ _ h => atom_disjoint (e.injective.ne h))
  have hi : iIndepFun (fun b : AtomIndex ι => fun ω => prmCount (ξ ω) (atom C b)) P := by
    exact hi₀.of_precomp e.surjective
  have hb : P.map (fun ω b => prmCount (ξ ω) (atom C b)) =
      Measure.pi (fun b : AtomIndex ι => poissonMeasure (η (atom C b)).toNNReal) := by
    unfold prmCount at hi ⊢
    rw [hi.map_fun_eq_pi_map]
    · congr 1
      funext b
      exact hξ.poisson (atom C b) (measurableSet_atom hC b) (atom_lt_top hfin b)
    · intro b
      exact (prmCount_measurable hξ.measurable
        (measurableSet_atom hC b)).aemeasurable
  calc
    P.map (fun ω i => prmCount (ξ ω) (C i)) =
        P.map (fun ω => atomSum (fun b => prmCount (ξ ω) (atom C b))) :=
      Measure.map_congr ((ae_atomSum hξ C hC hfin).mono fun _ h => funext h)
    _ = (P.map (fun ω b => prmCount (ξ ω) (atom C b))).map atomSum :=
      (Measure.map_map measurable_atomSum hvec).symm
    _ = _ := by rw [hb]

private def evalCell {X : Type*} [MeasurableSpace X] {k : ℕ}
    (A : Fin k → Set X) (r : Fin k → ℝ≥0∞) : Set (Measure X) :=
  {μ | ∀ i, μ (A i) ≤ r i}

private structure EvalCellData (X : Type*) [MeasurableSpace X] where
  n : ℕ
  sets : Fin n → Set X
  bounds : Fin n → ℝ≥0∞
  measurable_sets : ∀ i, MeasurableSet (sets i)

private def evalCellFamily (X : Type*) [MeasurableSpace X] : Set (Set (Measure X)) :=
  {s | ∃ d : EvalCellData X, evalCell d.sets d.bounds = s}

private lemma measurableSet_evalCell {X : Type*} [MeasurableSpace X] {k : ℕ}
    {A : Fin k → Set X} (hA : ∀ i, MeasurableSet (A i)) (r : Fin k → ℝ≥0∞) :
    MeasurableSet (evalCell A r) := by
  rw [show evalCell A r = ⋂ i, (fun μ : Measure X => μ (A i)) ⁻¹' Iic (r i) by
    ext μ; simp [evalCell]]
  exact MeasurableSet.iInter fun i => (Measure.measurable_coe (hA i)) measurableSet_Iic

private lemma isPiSystem_evalCellFamily (X : Type*) [MeasurableSpace X] :
    IsPiSystem (evalCellFamily X) := by
  rintro _ ⟨d₁, rfl⟩ _ ⟨d₂, rfl⟩ _
  refine ⟨⟨d₁.n + d₂.n, Fin.append d₁.sets d₂.sets, Fin.append d₁.bounds d₂.bounds, ?_⟩, ?_⟩
  · intro i
    induction i using Fin.addCases <;> simp [d₁.measurable_sets, d₂.measurable_sets]
  · ext μ
    simp only [evalCell, Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      constructor
      · intro i
        simpa using h (Fin.castAdd d₂.n i)
      · intro i
        simpa using h (Fin.natAdd d₁.n i)
    · rintro ⟨h₁, h₂⟩ i
      induction i using Fin.addCases with
      | left i => simpa using h₁ i
      | right i => simpa using h₂ i

private lemma generateFrom_evalCellFamily (X : Type*) [MeasurableSpace X] :
    (inferInstance : MeasurableSpace (Measure X)) = .generateFrom (evalCellFamily X) := by
  apply le_antisymm
  · refine iSup₂_le fun A hA => ?_
    have hm : Measurable[.generateFrom (evalCellFamily X)] (fun μ : Measure X => μ A) := by
      apply measurable_of_Iic
      intro r
      rw [show (fun μ : Measure X => μ A) ⁻¹' Iic r =
        evalCell (fun _ : Fin 1 => A) (fun _ => r) by ext μ; simp [evalCell]]
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨⟨1, fun _ => A, fun _ => r, fun _ => hA⟩, rfl⟩
    exact hm.comap_le
  · rw [MeasurableSpace.generateFrom_le_iff]
    rintro _ ⟨d, rfl⟩
    exact measurableSet_evalCell d.measurable_sets d.bounds

private noncomputable def natToENN {k : ℕ} (q : Fin k → ℕ) (i : Fin k) : ℝ≥0∞ := q i

private lemma map_evalCell_finite {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {ξ : Ω → Measure X} {η : Measure X}
    (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ}
    (A : Fin k → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, η (A i) < ⊤) (r : Fin k → ℝ≥0∞) :
    P.map ξ (evalCell A r) =
      Measure.pi (fun b : AtomIndex (Fin k) => poissonMeasure (η (atom A b)).toNNReal)
        (((natToENN (k := k) ∘ (atomSum (ι := Fin k)))) ⁻¹' Set.pi univ (fun i => Iic (r i))) := by
  have horigm : Measurable (fun ω i => prmCount (ξ ω) (A i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact prmCount_measurable hξ.measurable (hA i)
  have hnatm : Measurable (natToENN (k := k)) := by fun_prop
  have hce : ∀ᵐ ω ∂P, (fun i => ξ ω (A i)) =
      natToENN (fun i => prmCount (ξ ω) (A i)) :=
    (ae_all_iff.2 fun i => ae_natCount_cast hξ (hA i) (hfin i)).mono
      fun _ h => funext fun i => (h i).symm
  have hev : P.map (fun ω i => ξ ω (A i)) =
      (Measure.pi (fun b : AtomIndex (Fin k) => poissonMeasure (η (atom A b)).toNNReal)).map
        ((natToENN (k := k) ∘ (atomSum (ι := Fin k)))) := by
    calc
      P.map (fun ω i => ξ ω (A i)) =
          P.map (fun ω => natToENN (fun i => prmCount (ξ ω) (A i))) :=
        Measure.map_congr hce
      _ = (P.map (fun ω i => prmCount (ξ ω) (A i))).map natToENN :=
        (Measure.map_map hnatm horigm).symm
      _ = ((Measure.pi (fun b : AtomIndex (Fin k) =>
          poissonMeasure (η (atom A b)).toNNReal)).map atomSum).map natToENN := by
        rw [map_prmCount_arbitrary hξ A hA hfin]
      _ = _ := Measure.map_map hnatm measurable_atomSum
  have hevalm : Measurable (fun ω i => ξ ω (A i)) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (Measure.measurable_coe (hA i)).comp hξ.measurable
  have hbox : MeasurableSet (Set.pi univ (fun i => Iic (r i))) :=
    MeasurableSet.pi (Set.to_countable _) fun i _ => measurableSet_Iic
  calc
    P.map ξ (evalCell A r) =
        P.map (fun ω i => ξ ω (A i)) (Set.pi univ (fun i => Iic (r i))) := by
      rw [Measure.map_apply hξ.measurable (measurableSet_evalCell hA r),
        Measure.map_apply hevalm hbox]
      apply congrArg P
      ext ω
      simp [evalCell, Pi.le_def]
    _ = (Measure.pi (fun b : AtomIndex (Fin k) => poissonMeasure (η (atom A b)).toNNReal)).map
        ((natToENN (k := k) ∘ (atomSum (ι := Fin k)))) (Set.pi univ (fun i => Iic (r i))) :=
      congrArg (fun ν : Measure (Fin k → ℝ≥0∞) => ν (Set.pi univ (fun i => Iic (r i)))) hev
    _ = _ := Measure.map_apply ((by fun_prop : Measurable (natToENN (k := k))).comp
      measurable_atomSum) hbox

private lemma evalCell_finite_eq {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace X] {P : Measure Ω} {Q : Measure Ω'}
    {ξ : Ω → Measure X} {ζ : Ω' → Measure X} {η : Measure X}
    (hξ : IsPoissonRandomMeasure P ξ η) (hζ : IsPoissonRandomMeasure Q ζ η)
    {k : ℕ} (A : Fin k → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, η (A i) < ⊤) (r : Fin k → ℝ≥0∞) :
    P.map ξ (evalCell A r) = Q.map ζ (evalCell A r) := by
  rw [map_evalCell_finite hξ A hA hfin r, map_evalCell_finite hζ A hA hfin r]

private lemma evalCell_eq_iInter {X : Type*} [MeasurableSpace X] {η : Measure X} [SigmaFinite η] {k : ℕ}
    (A : Fin k → Set X) (r : Fin k → ℝ≥0∞) :
    evalCell A r = ⋂ n, evalCell (fun i => A i ∩ spanningSets η n) r := by
  ext μ
  simp only [evalCell, Set.mem_iInter]
  constructor
  · intro h n i
    exact (measure_mono Set.inter_subset_left).trans (h i)
  · intro h i
    have hu : A i = ⋃ n, A i ∩ spanningSets η n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets η, Set.inter_univ]
    have hm : Monotone (fun n => A i ∩ spanningSets η n) :=
      fun _ _ hab => Set.inter_subset_inter_right _ (spanningSets_mono hab)
    rw [hu]
    exact le_of_tendsto (tendsto_measure_iUnion_atTop hm)
      (Filter.Eventually.of_forall fun n => h n i)

private lemma law_evalCell_eq_limit {Ω X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] {P : Measure Ω} {ξ : Ω → Measure X} {η : Measure X} [SigmaFinite η]
    (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ}
    (A : Fin k → Set X) (hA : ∀ i, MeasurableSet (A i)) (r : Fin k → ℝ≥0∞) :
    Tendsto (fun n => P.map ξ (evalCell (fun i => A i ∩ spanningSets η n) r)) atTop
      (𝓝 (P.map ξ (evalCell A r))) := by
  let poissonIndependenceProb : IsProbabilityMeasure P := by
    have h := hξ.poisson ∅ MeasurableSet.empty (by simp)
    have hu := congrArg (fun μ : Measure ℕ => μ univ) h
    exact ⟨by simpa [Measure.map_const] using hu⟩
  rw [evalCell_eq_iInter (η := η) A r]
  have hi := tendsto_measure_iInter_atTop (μ := P)
    (s := fun n => ξ ⁻¹' evalCell (fun i => A i ∩ spanningSets η n) r)
    (fun n => ((measurableSet_evalCell
      (fun i => (hA i).inter (measurableSet_spanningSets η n)) r).preimage
      hξ.measurable).nullMeasurableSet)
    (fun a b hab => Set.preimage_mono fun μ h i => by
      change μ (A i ∩ spanningSets η a) ≤ r i
      have hs : A i ∩ spanningSets η a ⊆ A i ∩ spanningSets η b :=
        Set.inter_subset_inter_right _ (spanningSets_mono hab)
      exact (measure_mono hs).trans (h i))
    ⟨0, measure_ne_top _ _⟩
  have heq (n : ℕ) : P.map ξ (evalCell (fun i => A i ∩ spanningSets η n) r) =
      P (ξ ⁻¹' evalCell (fun i => A i ∩ spanningSets η n) r) :=
    Measure.map_apply hξ.measurable (measurableSet_evalCell
      (fun i => (hA i).inter (measurableSet_spanningSets η n)) r)
  simp_rw [heq]
  rw [Measure.map_apply hξ.measurable (MeasurableSet.iInter fun n =>
    measurableSet_evalCell (fun i => (hA i).inter (measurableSet_spanningSets η n)) r)]
  simp only [Set.preimage_iInter]
  exact hi

private lemma prm_map_eq {Ω Ω' X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] [MeasurableSpace X] {P : Measure Ω} {P' : Measure Ω'}
    {ξ : Ω → Measure X} {ξ' : Ω' → Measure X} {η : Measure X} [SigmaFinite η]
    (hξ : IsPoissonRandomMeasure P ξ η) (hξ' : IsPoissonRandomMeasure P' ξ' η) :
    P.map ξ = P'.map ξ' := by
  let poissonIndependenceProb : IsProbabilityMeasure P := by
    have h := hξ.poisson ∅ MeasurableSet.empty (by simp)
    have hu := congrArg (fun μ : Measure ℕ => μ univ) h
    exact ⟨by simpa [Measure.map_const] using hu⟩
  let poissonIndependenceProb' : IsProbabilityMeasure P' := by
    have h := hξ'.poisson ∅ MeasurableSet.empty (by simp)
    have hu := congrArg (fun μ : Measure ℕ => μ univ) h
    exact ⟨by simpa [Measure.map_const] using hu⟩
  apply ext_of_generate_finite (evalCellFamily X) (generateFrom_evalCellFamily X)
    (isPiSystem_evalCellFamily X)
  · rintro _ ⟨d, rfl⟩
    have hlim₁ := law_evalCell_eq_limit hξ d.sets d.measurable_sets d.bounds
    have hlim₂ := law_evalCell_eq_limit hξ' d.sets d.measurable_sets d.bounds
    apply tendsto_nhds_unique hlim₁
    apply hlim₂.congr'
    filter_upwards [] with n
    exact (evalCell_finite_eq hξ hξ' _ (fun i => (d.measurable_sets i).inter
      (measurableSet_spanningSets η n)) (fun i => by
        apply (measure_mono inter_subset_right).trans_lt
        exact measure_spanningSets_lt_top η n) d.bounds).symm
  · simp

private lemma iIndepFun_sigma_groups {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {β : ι → Type*} [∀ i, Fintype (β i)]
    {γ : (i : ι) → β i → Type*} [∀ i b, MeasurableSpace (γ i b)]
    {f : (p : Σ i, β i) → Ω₀ → γ p.1 p.2}
    (hf : iIndepFun f P₀) (hmeas : ∀ p, Measurable (f p)) :
    iIndepFun (fun (i : ι) (ω : Ω₀) (b : β i) => f ⟨i, b⟩ ω) P₀ := by
  classical
  let m (i : ι) : MeasurableSpace Ω₀ :=
    MeasurableSpace.comap (fun ω (b : β i) => f ⟨i, b⟩ ω) inferInstance
  let boxes (i : ι) : Set (Set (∀ b : β i, γ i b)) :=
    Set.pi univ '' Set.univ.pi (fun _ : β i => {s : Set (γ i _) | MeasurableSet s})
  let π (i : ι) : Set (Set Ω₀) :=
    {s | ∃ t : ∀ b : β i, Set (γ i b),
      (∀ b, MeasurableSet (t b)) ∧ s = (fun ω (b : β i) => f ⟨i, b⟩ ω) ⁻¹' Set.pi univ t}
  have hπeq (i : ι) : π i = {s | ∃ t ∈ boxes i,
      (fun ω (b : β i) => f ⟨i, b⟩ ω) ⁻¹' t = s} := by
    ext s
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Set.pi univ t, ?_, rfl⟩
      refine Set.mem_image_of_mem _ ?_
      rw [Set.mem_univ_pi]
      exact ht
    · rintro ⟨t, ht, rfl⟩
      rcases ht with ⟨t', ht', rfl⟩
      rw [Set.mem_univ_pi] at ht'
      exact ⟨t', ht', rfl⟩
  have hpi (i : ι) : IsPiSystem (π i) := by
    rw [hπeq]
    exact (isPiSystem_pi.comap (fun ω (b : β i) => f ⟨i, b⟩ ω))
  have hgen (i : ι) : m i = MeasurableSpace.generateFrom (π i) := by
    have hinst : (inferInstance : MeasurableSpace (∀ b : β i, γ i b)) =
        MeasurableSpace.generateFrom (boxes i) := by
      change (MeasurableSpace.pi : MeasurableSpace (∀ b : β i, γ i b)) =
        MeasurableSpace.generateFrom (boxes i)
      have h := generateFrom_pi_eq (C := fun b : β i => {s : Set (γ i b) | MeasurableSet s})
        (fun _ => isCountablySpanning_measurableSet)
      have hfun : (fun b : β i => MeasurableSpace.generateFrom
          ({s : Set (γ i b) | MeasurableSet s})) =
          (fun b : β i => (inferInstance : MeasurableSpace (γ i b))) :=
        funext fun b => MeasurableSpace.generateFrom_measurableSet
      rw [hfun] at h
      simpa [boxes] using h
    dsimp [m]
    rw [hinst, MeasurableSpace.comap_generateFrom]
    congr 1
    rw [hπeq]
    rfl
  have hle (i : ι) : m i ≤ (inferInstance : MeasurableSpace Ω₀) := by
    apply Measurable.comap_le
    exact measurable_pi_iff.mpr fun b => hmeas ⟨i, b⟩
  refine iIndepSets.iIndep hle π hpi hgen ?_
  rw [iIndepSets_iff]
  intro S s hs
  let t (i : ι) : ∀ b : β i, Set (γ i b) :=
    if hi : i ∈ S then Classical.choose (hs i hi) else fun _ => univ
  have ht_meas (i : ι) (b : β i) : MeasurableSet (t i b) := by
    by_cases hi : i ∈ S
    · have h := (Classical.choose_spec (hs i hi)).1 b
      simpa [t, hi] using h
    · simp [t, hi]
  have hs_eq (i : ι) (hi : i ∈ S) :
      s i = (fun ω (b : β i) => f ⟨i, b⟩ ω) ⁻¹' Set.pi univ (t i) := by
    simpa [t, hi] using (Classical.choose_spec (hs i hi)).2
  let U : Finset (Σ i, β i) := S.sigma (fun i => Finset.univ)
  let u (p : Σ i, β i) : Set (γ p.1 p.2) := t p.1 p.2
  have hleft : (⋂ i ∈ S, s i) = ⋂ p ∈ U, f p ⁻¹' u p := by
    ext ω
    simp only [Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hω p hp
      have hpS : p.1 ∈ S := (Finset.mem_sigma.mp hp).1
      have h := hω p.1 hpS
      rw [hs_eq p.1 hpS] at h
      simpa using h p.2
    · intro hω i hi
      rw [hs_eq i hi]
      intro b
      simpa using hω ⟨i, b⟩ (Finset.mem_sigma.mpr ⟨hi, Finset.mem_univ b⟩)
  have hind := hf.measure_inter_preimage_eq_mul U (sets := u) (fun p _ => ht_meas p.1 p.2)
  have hpair (i : ι) :
      P₀ ((fun ω (b : β i) => f ⟨i, b⟩ ω) ⁻¹' Set.pi univ (t i)) =
        ∏ b : β i, P₀ (f ⟨i, b⟩ ⁻¹' t i b) := by
    have hset : (fun ω (b : β i) => f ⟨i, b⟩ ω) ⁻¹' Set.pi univ (t i) =
        ⋂ p ∈ ({i} : Finset ι).sigma (fun j : ι => (Finset.univ : Finset (β j))),
          f p ⁻¹' t p.1 p.2 := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Set.mem_iInter, Finset.mem_sigma, Finset.mem_singleton]
      constructor
      · intro h p hp
        have hp' : p.1 = i := hp.1
        subst hp'
        exact h p.2
      · intro h b
        exact h ⟨i, b⟩ ⟨rfl, Finset.mem_univ b⟩
    rw [hset, hf.measure_inter_preimage_eq_mul _ (sets := fun p => t p.1 p.2) (fun p _ => ht_meas p.1 p.2)]
    rw [Finset.prod_sigma]
    simp
  rw [hleft, hind, Finset.prod_sigma]
  apply Finset.prod_congr rfl
  intro i hi
  rw [hs_eq i hi]
  exact (hpair i).symm

private lemma prob_evalCell_finite_eq_prod {Ω₀ X : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace X] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : Ω₀ → Measure X} {η : Measure X}
    (hξ : IsPoissonRandomMeasure P₀ ξ η)
    {ι : Type*} [Fintype ι]
    (A : ι → Set X)
    (hAd : Pairwise fun i j => Disjoint (A i) (A j))
    {m : ι → ℕ} (C : ∀ i, Fin (m i) → Set X)
    (hC : ∀ i j, MeasurableSet (C i j))
    (hCsub : ∀ i j, C i j ⊆ A i)
    (hfin : ∀ i j, η (C i j) < ⊤)
    (r : ∀ i, Fin (m i) → ℝ≥0∞) :
    P₀ (⋂ i, (fun ω => (ξ ω).restrict (A i)) ⁻¹' evalCell (C i) (r i)) =
      ∏ i, P₀ ((fun ω => (ξ ω).restrict (A i)) ⁻¹' evalCell (C i) (r i)) := by
  classical
  let β (i : ι) : Type _ := AtomIndex (Fin (m i))
  let G (p : Σ i, β i) : Set X := atom (C p.1) p.2
  have hGmeas (p : Σ i, β i) : MeasurableSet (G p) := measurableSet_atom (hC p.1) p.2
  have hGfin (p : Σ i, β i) : η (G p) < ⊤ := atom_lt_top (hfin p.1) p.2
  have hdisjG : ∀ p q : Σ i, β i, p ≠ q → Disjoint (G p) (G q) := by
    intro p q hpq
    rcases p with ⟨i, b⟩
    rcases q with ⟨j, c⟩
    by_cases hij : i = j
    · subst j
      have hb : b ≠ c := fun h => hpq (by rw [h])
      exact atom_disjoint hb
    · obtain ⟨l, hl⟩ := b.2
      obtain ⟨l', hl'⟩ := c.2
      exact (hAd hij).mono
        ((atom_subset b hl).trans (hCsub i l))
        ((atom_subset c hl').trans (hCsub j l'))
  let e : Fin (Fintype.card (Σ i, β i)) ≃ (Σ i, β i) :=
    (Fintype.equivFin (Σ i, β i)).symm
  have hi₀ := hξ.indep (Fintype.card (Σ i, β i)) (fun q => G (e q))
    (fun q => hGmeas (e q)) (fun q => hGfin (e q))
    (fun q q' h => hdisjG _ _ (e.injective.ne h))
  have hfind : iIndepFun (fun p ω => prmCount (ξ ω) (G p)) P₀ :=
    hi₀.of_precomp e.surjective
  have hfind_meas (p : Σ i, β i) :
      Measurable (fun ω => prmCount (ξ ω) (G p)) :=
    prmCount_measurable hξ.measurable (hGmeas p)
  have hW : iIndepFun (fun (i : ι) (ω : Ω₀) (b : β i) =>
      prmCount (ξ ω) (G ⟨i, b⟩)) P₀ :=
    iIndepFun_sigma_groups (β := β) (γ := fun _ _ => ℕ)
      (f := fun p ω => prmCount (ξ ω) (G p)) hfind hfind_meas
  let E (i : ι) : Set (β i → ℕ) :=
    {q | ∀ j : Fin (m i),
      ((∑ b ∈ Finset.univ.filter (fun b : β i => b.1 j), q b : ℕ) : ℝ≥0∞) ≤ r i j}
  have hsum_meas (i : ι) (j : Fin (m i)) :
      Measurable (fun q : β i → ℕ =>
        ((∑ b ∈ Finset.univ.filter (fun b : β i => b.1 j), q b : ℕ) : ℝ≥0∞)) := by
    exact (measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0∞))).comp
      (Finset.measurable_sum _ fun b _ => measurable_pi_apply b)
  have hEmeas (i : ι) : MeasurableSet (E i) := by
    rw [show E i = ⋂ j : Fin (m i),
        (fun q : β i → ℕ =>
          ((∑ b ∈ Finset.univ.filter (fun b : β i => b.1 j), q b : ℕ) : ℝ≥0∞)) ⁻¹'
            Iic (r i j) by
      ext q
      simp [E]]
    exact MeasurableSet.iInter fun j => (hsum_meas i j) measurableSet_Iic
  have hfactor := hW.measure_inter_preimage_eq_mul Finset.univ (sets := E)
    (fun i _ => hEmeas i)
  have hfactor' : P₀ (⋂ i, (fun ω (b : β i) =>
      prmCount (ξ ω) (G ⟨i, b⟩)) ⁻¹' E i) =
      ∏ i, P₀ ((fun ω (b : β i) => prmCount (ξ ω) (G ⟨i, b⟩)) ⁻¹' E i) := by
    simpa using hfactor
  have haeCast : ∀ᵐ ω ∂P₀, ∀ i j,
      (prmCount (ξ ω) (C i j) : ℝ≥0∞) = ξ ω (C i j) :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      ae_natCount_cast hξ (hC i j) (hfin i j)
  have haeAtom : ∀ᵐ ω ∂P₀, ∀ i j,
      prmCount (ξ ω) (C i j) =
        ∑ b ∈ Finset.univ.filter (fun b : β i => b.1 j),
          prmCount (ξ ω) (atom (C i) b) :=
    ae_all_iff.2 fun i => ae_atomSum hξ (C i) (hC i) (hfin i)
  have heqEvent (i : ι) : ∀ᵐ ω ∂P₀,
      (fun ω => (ξ ω).restrict (A i)) ω ∈ evalCell (C i) (r i) ↔
        (fun ω (b : β i) => prmCount (ξ ω) (G ⟨i, b⟩)) ω ∈ E i := by
    filter_upwards [haeCast, haeAtom] with ω hcast hatom
    simp only [evalCell, Set.mem_ofPred_eq, E]
    apply forall_congr'
    intro j
    rw [Measure.restrict_apply (hC i j), Set.inter_eq_left.mpr (hCsub i j)]
    have hsum : ((∑ b ∈ Finset.univ.filter (fun b : β i => b.1 j),
        prmCount (ξ ω) (atom (C i) b) : ℕ) : ℝ≥0∞) =
        (prmCount (ξ ω) (C i j) : ℝ≥0∞) :=
      congrArg (fun n : ℕ => (n : ℝ≥0∞)) (hatom i j).symm
    rw [hsum, hcast i j]
  have hLM : (⋂ i, (fun ω => (ξ ω).restrict (A i)) ⁻¹' evalCell (C i) (r i)) =ᵐ[P₀]
      (⋂ i, (fun ω (b : β i) => prmCount (ξ ω) (G ⟨i, b⟩)) ⁻¹' E i) := by
    filter_upwards [ae_all_iff.2 heqEvent] with ω hω
    simp only [Set.mem_iInter, Set.mem_preimage, hω]
  have hmarg (i : ι) :
      P₀ ((fun ω => (ξ ω).restrict (A i)) ⁻¹' evalCell (C i) (r i)) =
        P₀ ((fun ω (b : β i) => prmCount (ξ ω) (G ⟨i, b⟩)) ⁻¹' E i) :=
    measure_congr (Filter.eventuallyEqSet_iff.mpr
      (by simpa only [Set.mem_preimage] using heqEvent i))
  calc
    P₀ (⋂ i, (fun ω => (ξ ω).restrict (A i)) ⁻¹' evalCell (C i) (r i)) =
        P₀ (⋂ i, (fun ω (b : β i) => prmCount (ξ ω) (G ⟨i, b⟩)) ⁻¹' E i) :=
      measure_congr hLM
    _ = ∏ i, P₀ ((fun ω (b : β i) => prmCount (ξ ω) (G ⟨i, b⟩)) ⁻¹' E i) := hfactor'
    _ = ∏ i, P₀ ((fun ω => (ξ ω).restrict (A i)) ⁻¹' evalCell (C i) (r i)) := by
      apply Finset.prod_congr rfl
      intro i _
      exact (hmarg i).symm

private lemma prob_evalCell_eq_prod {Ω₀ X : Type*} [MeasurableSpace Ω₀]
    [MeasurableSpace X] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : Ω₀ → Measure X} {η : Measure X} [SigmaFinite η]
    (hξ : IsPoissonRandomMeasure P₀ ξ η)
    {ι : Type*} [Fintype ι]
    (A : ι → Set X) (hA : ∀ i, MeasurableSet (A i))
    (hAd : Pairwise fun i j => Disjoint (A i) (A j))
    {m : ι → ℕ} (B : ∀ i, Fin (m i) → Set X)
    (hB : ∀ i j, MeasurableSet (B i j))
    (r : ∀ i, Fin (m i) → ℝ≥0∞) :
    P₀ (⋂ i, (fun ω => (ξ ω).restrict (A i)) ⁻¹' evalCell (B i) (r i)) =
      ∏ i, P₀ ((fun ω => (ξ ω).restrict (A i)) ⁻¹' evalCell (B i) (r i)) := by
  let R (i : ι) (ω : Ω₀) : Measure X := (ξ ω).restrict (A i)
  have hRmeas (i : ι) : Measurable (R i) :=
    measurable_restrict_measure hξ.measurable (hA i)
  let D (i : ι) (j : Fin (m i)) : Set X := B i j ∩ A i
  have hDmeas (i : ι) (j : Fin (m i)) : MeasurableSet (D i j) :=
    (hB i j).inter (hA i)
  have hDsub (i : ι) (j : Fin (m i)) : D i j ⊆ A i := Set.inter_subset_right
  let C (n : ℕ) (i : ι) (j : Fin (m i)) : Set X := D i j ∩ spanningSets η n
  have hCmeas (n : ℕ) (i : ι) (j : Fin (m i)) : MeasurableSet (C n i j) :=
    (hDmeas i j).inter (measurableSet_spanningSets η n)
  have hCsub (n : ℕ) (i : ι) (j : Fin (m i)) : C n i j ⊆ A i :=
    Set.inter_subset_left.trans (hDsub i j)
  have hCfin (n : ℕ) (i : ι) (j : Fin (m i)) : η (C n i j) < ⊤ :=
    (measure_mono Set.inter_subset_right).trans_lt (measure_spanningSets_lt_top η n)
  let L : Set Ω₀ := ⋂ i, R i ⁻¹' evalCell (B i) (r i)
  let En (n : ℕ) : Set Ω₀ := ⋂ i, R i ⁻¹' evalCell (C n i) (r i)
  let Mi (i : ι) : Set Ω₀ := R i ⁻¹' evalCell (D i) (r i)
  let Min (n : ℕ) (i : ι) : Set Ω₀ := R i ⁻¹' evalCell (C n i) (r i)
  have hBM (i : ι) : R i ⁻¹' evalCell (B i) (r i) = Mi i := by
    ext ω
    simp only [Set.mem_preimage, evalCell, Set.mem_ofPred_eq, Mi]
    apply forall_congr'
    intro j
    rw [Measure.restrict_apply (hB i j), Measure.restrict_apply (hDmeas i j)]
    have hset : D i j ∩ A i = B i j ∩ A i := by
      simp [D, Set.inter_assoc]
    rw [hset]
  have hD_eq (i : ι) : Mi i = ⋂ n, Min n i := by
    dsimp [Mi, Min]
    rw [← Set.preimage_iInter]
    congr 1
    exact evalCell_eq_iInter (η := η) (D i) (r i)
  have hL : L = ⋂ n, En n := by
    calc
      L = ⋂ i, Mi i := by simp only [L, hBM]
      _ = ⋂ i, ⋂ n, Min n i := by
        apply Set.iInter_congr
        intro i
        exact hD_eq i
      _ = ⋂ n, ⋂ i, Min n i := Set.iInter_comm (fun i n => Min n i)
      _ = ⋂ n, En n := rfl
  have hEnmeas (n : ℕ) : MeasurableSet (En n) := by
    dsimp [En]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_evalCell (hCmeas n i) (r i)).preimage (hRmeas i)
  have hEnanti : Antitone En := by
    intro a b hab ω hω
    simp only [En, Set.mem_iInter, Set.mem_preimage] at hω ⊢
    intro i j
    simp only [evalCell, Set.mem_ofPred_eq] at hω ⊢
    exact (measure_mono
      (Set.inter_subset_inter_right _ (spanningSets_mono hab))).trans (hω i j)
  have hlimL : Tendsto (fun n => P₀ (En n)) atTop (𝓝 (P₀ L)) := by
    have hcont := tendsto_measure_iInter_atTop (μ := P₀) (s := En)
      (fun n => (hEnmeas n).nullMeasurableSet) hEnanti ⟨0, measure_ne_top _ _⟩
    simpa only [hL, Function.comp_def] using hcont
  have hfinite (n : ℕ) : P₀ (En n) = ∏ i, P₀ (Min n i) := by
    have h := prob_evalCell_finite_eq_prod hξ A hAd (m := m) (C := C n)
      (hCmeas n) (hCsub n) (hCfin n) r
    simpa [En, Min, R] using h
  have hlimMin (i : ι) :
      Tendsto (fun n => P₀ (Min n i)) atTop (𝓝 (P₀ (Mi i))) := by
    have hanti : Antitone (fun n => Min n i) := by
      intro a b hab ω hω
      simp only [Min, Set.mem_preimage, evalCell, Set.mem_ofPred_eq] at hω ⊢
      intro j
      exact (measure_mono
        (Set.inter_subset_inter_right _ (spanningSets_mono hab))).trans (hω j)
    have hmeasn (n : ℕ) : MeasurableSet (Min n i) :=
      (measurableSet_evalCell (hCmeas n i) (r i)).preimage (hRmeas i)
    have hcont := tendsto_measure_iInter_atTop (μ := P₀) (s := fun n => Min n i)
      (fun n => (hmeasn n).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    simpa only [hD_eq i, Function.comp_def] using hcont
  have hlimR : Tendsto (fun n => ∏ i, P₀ (Min n i)) atTop
      (𝓝 (∏ i, P₀ (Mi i))) := by
    simpa using ENNReal.tendsto_finsetProd_of_ne_top (Finset.univ : Finset ι)
      (f := fun i n => P₀ (Min n i)) (a := fun i => P₀ (Mi i))
      (fun i _ => hlimMin i) (fun i _ => measure_ne_top _ _)
  have hlimR' : Tendsto (fun n => P₀ (En n)) atTop (𝓝 (∏ i, P₀ (Mi i))) :=
    hlimR.congr' (Filter.Eventually.of_forall fun n => (hfinite n).symm)
  have heq := tendsto_nhds_unique hlimL hlimR'
  calc
    P₀ (⋂ i, (fun ω => (ξ ω).restrict (A i)) ⁻¹' evalCell (B i) (r i)) = P₀ L := rfl
    _ = ∏ i, P₀ (Mi i) := heq
    _ = ∏ i, P₀ ((fun ω => (ξ ω).restrict (A i)) ⁻¹' evalCell (B i) (r i)) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [hBM i]

/-- The restrictions of a Poisson random measure to disjoint sets are independent. -/
theorem iIndepFun_restrict_poisson [SigmaFinite η] (hξ : IsPoissonRandomMeasure P ξ η) {k : ℕ} {A : Fin k → Set M}
    (hA : ∀ i, MeasurableSet (A i)) (hd : Pairwise fun i j => Disjoint (A i) (A j)) :
    iIndepFun (fun i ω => (ξ ω).restrict (A i)) P := by
  classical
  let R (i : Fin k) (ω : Ω) : Measure M := (ξ ω).restrict (A i)
  have hRmeas (i : Fin k) : Measurable (R i) :=
    measurable_restrict_measure hξ.measurable (hA i)
  let π (i : Fin k) : Set (Set Ω) :=
    {s | ∃ t ∈ evalCellFamily M, R i ⁻¹' t = s}
  have hpi (i : Fin k) : IsPiSystem (π i) :=
    (isPiSystem_evalCellFamily M).comap (R i)
  have hgen (i : Fin k) :
      MeasurableSpace.comap (R i) (inferInstance : MeasurableSpace (Measure M)) =
        MeasurableSpace.generateFrom (π i) := by
    rw [generateFrom_evalCellFamily M, MeasurableSpace.comap_generateFrom]
    rfl
  have hle (i : Fin k) :
      MeasurableSpace.comap (R i) (inferInstance : MeasurableSpace (Measure M)) ≤
        (inferInstance : MeasurableSpace Ω) :=
    (hRmeas i).comap_le
  refine iIndepSets.iIndep hle π hpi hgen ?_
  rw [iIndepSets_iff]
  intro S s hs
  have hinter : (⋂ i ∈ S, s i) = ⋂ i : S, s i.1 := by
    ext ω
    simp
  rw [hinter, ← Finset.prod_coe_sort S (fun i => P (s i))]
  let t (i : S) : Set (Measure M) := Classical.choose (hs i.1 i.2)
  have ht_mem (i : S) : t i ∈ evalCellFamily M := (Classical.choose_spec (hs i.1 i.2)).1
  have ht_eq (i : S) : R i.1 ⁻¹' t i = s i.1 := (Classical.choose_spec (hs i.1 i.2)).2
  let d (i : S) : EvalCellData M := Classical.choose (ht_mem i)
  have hd_eq (i : S) : evalCell (d i).sets (d i).bounds = t i :=
    Classical.choose_spec (ht_mem i)
  have hdisj : Pairwise fun i j : S => Disjoint (A i.1) (A j.1) := by
    intro i j hij
    exact hd (fun h : i.1 = j.1 => hij (Subtype.ext h))
  have h := prob_evalCell_eq_prod hξ (fun i : S => A i.1) (fun i => hA i.1) hdisj
    (m := fun i : S => (d i).n) (B := fun i : S => (d i).sets)
    (hB := fun i => (d i).measurable_sets) (r := fun i : S => (d i).bounds)
  simpa [R, hd_eq, ht_eq] using h

set_option linter.unusedSectionVars false in
/-- Two Poisson random measures with the same sigma-finite intensity have the same law. -/
theorem identDistrib_poisson [SigmaFinite η] (hξ : IsPoissonRandomMeasure P ξ η)
    (hξ' : IsPoissonRandomMeasure P' ξ' η) : IdentDistrib ξ ξ' P P' := by
  exact ⟨hξ.measurable.aemeasurable, hξ'.measurable.aemeasurable, prm_map_eq hξ hξ'⟩

set_option linter.unusedSectionVars false in
/-- The image of a Poisson random measure by a measurable equivalence is a Poisson random measure. -/
theorem isPoissonRandomMeasure_map_equiv (hξ : IsPoissonRandomMeasure P ξ η) (e : M ≃ᵐ M') :
    IsPoissonRandomMeasure P (fun ω => (ξ ω).map e) (η.map e) := by
  refine ⟨(Measure.measurable_map e e.measurable).comp hξ.measurable, ?_, ?_, ?_⟩
  · intro B hB hηB
    have hpre : MeasurableSet (e ⁻¹' B) := e.measurable hB
    have hfin : η (e ⁻¹' B) < ⊤ := by
      simpa only [Measure.map_apply e.measurable hB] using hηB
    filter_upwards [hξ.counting (e ⁻¹' B) hpre hfin] with ω hω
    obtain ⟨points, hpoints⟩ := hω
    refine ⟨points.map e, ?_⟩
    rw [e.restrict_map (ξ ω) B, hpoints]
    have hmap_list : ∀ points : List M,
        ((points.map Measure.dirac).sum).map e =
          ((points.map e).map Measure.dirac).sum := by
      intro points
      induction points with
      | nil => simp
      | cons a points ih =>
        simp only [List.map_cons, List.sum_cons, Measure.map_add _ _ e.measurable, ih,
          Measure.map_dirac' e.measurable]
    exact hmap_list points
  · intro B hB hηB
    have hpre : MeasurableSet (e ⁻¹' B) := e.measurable hB
    have hfin : η (e ⁻¹' B) < ⊤ := by
      simpa only [Measure.map_apply e.measurable hB] using hηB
    have hev : ∀ ω, ((ξ ω).map e) B = ξ ω (e ⁻¹' B) := fun ω =>
      Measure.map_apply e.measurable hB
    simp_rw [hev]
    have hηeq : (η.map e) B = η (e ⁻¹' B) := Measure.map_apply e.measurable hB
    rw [hηeq]
    exact hξ.poisson (e ⁻¹' B) hpre hfin
  · intro k B hB hfin hdisj
    have hpre : ∀ i, MeasurableSet (e ⁻¹' B i) := fun i => e.measurable (hB i)
    have hfin' : ∀ i, η (e ⁻¹' B i) < ⊤ := fun i => by
      have h := hfin i
      rwa [Measure.map_apply e.measurable (hB i)] at h
    have hdisj' : ∀ i j, i ≠ j → Disjoint (e ⁻¹' B i) (e ⁻¹' B j) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun x hx hy =>
        Set.disjoint_left.mp (hdisj i j hij) hx hy
    have hind := hξ.indep k (fun i => e ⁻¹' B i) hpre hfin' hdisj'
    exact hind.congr fun i => Filter.Eventually.of_forall fun ω => by
      simp only [Measure.map_apply e.measurable (hB i)]

end LevyMaps
