import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TRANSVERSE_PLANE_FINRANK

namespace EMClassification
noncomputable section

/-- Ordinary coordinates on the original two-dimensional lip label
plane. They are used only to take the two remaining columns of the same
native basis, never to change the true physical screen. -/
def originalCornerTransverseLabelCoefficients
    (e : SpaceModel) (he : ‖e‖ = 1) :
    (Fin 2 → ℝ) ≃ₗ[ℝ] OriginalCornerTransversePlane e :=
  ((Module.finBasis ℝ (OriginalCornerTransversePlane e)).reindex
    (finCongr (original_corner_true_transverse_plane_finrank e he))).equivFun.symm

end
end EMClassification
#print axioms EMClassification.originalCornerTransverseLabelCoefficients