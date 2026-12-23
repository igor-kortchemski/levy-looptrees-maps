module

public import LevyMaps.Proofs.Theorem12.TreeWord
public import LevyMaps.Proofs.Theorem12.PairCodes
public import LevyMaps.Proofs.Theorem12.VervaatWord
public import LevyMaps.Proofs.Theorem12.WordCutoff
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.ProductMeasure

/-!
# Words with random labels
-/

@[expose] public section

noncomputable section

namespace LevyMaps

open Set MeasureTheory ProbabilityTheory BGW.RandomMaps
open scoped unitInterval BGW.RandomMaps.LabelBridge

/-- Every set of bridges is measurable. -/
instance instMeasurableSpaceLabelBridge (k : ℕ) : MeasurableSpace (LabelBridge k) := ⊤

instance instDiscreteMeasurableSpaceLabelBridge (k : ℕ) : DiscreteMeasurableSpace (LabelBridge k) :=
  ⟨fun _ => trivial⟩

theorem measurable_wordLabel (k : ℕ → ℕ) :
    Measurable fun (β : ∀ i : ℕ, LabelBridge (k i)) (b : ℕ) => wordLabel k β b := by
  refine measurable_pi_iff.2 fun b => ?_
  unfold wordLabel
  exact Finset.measurable_fun_sum _ fun i _ => (Measurable.of_discrete
    (f := fun c : LabelBridge (k i) => c.value ⟨k i - wordResidual k i b, by omega⟩)).comp
      (measurable_pi_apply i)

/-- The law of the labels of the word `k` decorated by independent uniform bridges. -/
def labelLaw (k : ℕ → ℕ) : Measure (ℕ → ℤ) :=
  (Measure.infinitePi fun i => (uniformOn univ : Measure (LabelBridge (k i)))).map
    fun β b => wordLabel k β b

instance instIsProbabilityMeasureLabelLaw (k : ℕ → ℕ) : IsProbabilityMeasure (labelLaw k) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.map _ _))

/-- The labels of the word read from the position `m x p` of the arrangement `p` of the degrees `x`. -/
def labelKernel {n : ℕ} (m : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) :
    Kernel ((Fin n → ℕ) × Equiv.Perm (Fin n)) (ℕ → ℤ) :=
  Kernel.ofFunOfCountable fun ω => labelLaw (rotatedWord m ω)

instance instIsMarkovKernelLabelKernel {n : ℕ} (m : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) :
    IsMarkovKernel (labelKernel m) :=
  ⟨fun ω => inferInstanceAs (IsProbabilityMeasure (labelLaw (rotatedWord m ω)))⟩

/-- The joint law of an arranged row of degrees and of the labels of the word read from the position `m`. -/
def labelledWordLaw {n : ℕ} (ν : Measure (Fin n → ℕ)) (m : (Fin n → ℕ) → Equiv.Perm (Fin n) → ℕ) :
    Measure (((Fin n → ℕ) × Equiv.Perm (Fin n)) × (ℕ → ℤ)) :=
  arrangedLaw ν ⊗ₘ labelKernel m

end LevyMaps
