module

public import LevyMaps.Statements.Definitions
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The dimensions are invariant under isometries
-/

@[expose] public section

namespace LevyMaps

open Set Filter Topology

variable {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]

theorem boxRatio_image (e : E ≃ᵢ F) (A : Set E) : boxRatio (e '' A) = boxRatio A := by
  funext ε
  rw [boxRatio, boxRatio, e.isometry.coveringNumber_image' e.injective.injOn]

theorem lowerMinkowskiDim_image (e : E ≃ᵢ F) (A : Set E) : lowerMinkowskiDim (e '' A) = lowerMinkowskiDim A := by
  rw [lowerMinkowskiDim, lowerMinkowskiDim, boxRatio_image]

theorem upperMinkowskiDim_image (e : E ≃ᵢ F) (A : Set E) : upperMinkowskiDim (e '' A) = upperMinkowskiDim A := by
  rw [upperMinkowskiDim, upperMinkowskiDim, boxRatio_image]

private theorem packingDim_image_le {E F : Type*} [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    (e : E ≃ᵢ F) (A : Set E) : packingDim (e '' A) ≤ packingDim A := by
  refine le_iInf₂ fun s hs => iInf₂_le_of_le (fun i => e '' s i) ?_ ?_
  · rw [← image_iUnion]
    exact image_mono hs
  · simp only [upperMinkowskiDim_image, le_refl]

theorem packingDim_image (e : E ≃ᵢ F) (A : Set E) : packingDim (e '' A) = packingDim A := by
  refine le_antisymm (packingDim_image_le e A) ?_
  have h := packingDim_image_le e.symm (e '' A)
  rwa [← image_comp, IsometryEquiv.symm_comp_self, image_id] at h

end LevyMaps
