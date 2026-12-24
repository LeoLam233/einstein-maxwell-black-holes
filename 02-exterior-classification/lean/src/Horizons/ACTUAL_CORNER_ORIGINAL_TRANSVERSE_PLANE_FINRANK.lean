import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TRANSVERSE_TRUE_PLANE_FRAME_R2
import TOD6_HORIZON_GENERATOR_ACTUAL_TUBE_FRAME_COLUMNS_INVERSE

open Set Filter Function Metric
namespace EMClassification
noncomputable section

/-- The actual chosen spatial transversal is two-dimensional;
the missing direction is literally the original unit axis. -/
theorem original_corner_true_transverse_plane_finrank
    (e : SpaceModel) (he : ‖e‖ = 1) :
    Module.finrank ℝ (OriginalCornerTransversePlane e) = 2 := by
  have h := (originalCornerTransverseFrame e he).finrank_eq
  rw [Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin] at h
  omega

def originalCornerTransverseContinuousFrame (e : SpaceModel) (he : ‖e‖ = 1) :
    (OriginalCornerTransversePlane e × ℝ) ≃L[ℝ] SpaceModel :=
  (originalCornerTransverseFrame e he).toContinuousLinearEquiv

end
end EMClassification
#print axioms EMClassification.original_corner_true_transverse_plane_finrank
