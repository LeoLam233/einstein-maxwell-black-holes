import TOD6_HORIZON_ACTUAL_CORNER_ORIGINAL_TRANSVERSE_PLANE_FINRANK
import TOD6_HORIZON_ACTUAL_CORNER_VERTICAL_FIRST_JET_BASE_R4

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

/-- Restrict the redundant vertical parameter to the original
orthogonal transversal. This exact right inverse recovers the
actual ambient spatial point, with no replacement graph. -/
def originalCornerVerticalTrueRightInverse (e : SpaceModel) (he : ‖e‖ = 1) :
    SpaceModel →L[ℝ] OriginalCornerVerticalDomain :=
  let V := OriginalCornerTransversePlane e
  let P : (V × ℝ) →L[ℝ] (SpaceModel × ℝ) :=
    (V.subtypeL.comp (ContinuousLinearMap.fst ℝ V ℝ)).prod (ContinuousLinearMap.snd ℝ V ℝ)
  P.comp (originalCornerTransverseContinuousFrame e he).symm.toContinuousLinearMap

theorem original_corner_vertical_true_right_inverse_reads_same_spatial
    (e : SpaceModel) (he : ‖e‖ = 1) (x : SpaceModel) :
    originalCornerVerticalAffine e (originalCornerVerticalTrueRightInverse e he x) = x := by
  let V := OriginalCornerTransversePlane e
  let T := originalCornerTransverseContinuousFrame e he
  let w := T.symm x
  change originalCornerVerticalAffine e ((w.1:SpaceModel),w.2) = x
  change (w.1:SpaceModel)+w.2 • e = x
  exact T.apply_symm_apply x

theorem original_corner_vertical_true_right_inverse_at_original_axis_split
    (e : SpaceModel) (he : ‖e‖ = 1) (y : OriginalCornerTransversePlane e) (t : ℝ) :
    originalCornerVerticalTrueRightInverse e he ((y:SpaceModel)+t • e) = ((y:SpaceModel),t) := by
  let T := originalCornerTransverseContinuousFrame e he
  have h : (y:SpaceModel)+t • e = T (y,t) := rfl
  rw [h]
  change ((T.symm (T (y,t))).1.val, (T.symm (T (y,t))).2) = ((y:SpaceModel),t)
  rw [T.symm_apply_apply]

end
end EMClassification
#print axioms EMClassification.original_corner_vertical_true_right_inverse_reads_same_spatial
#print axioms EMClassification.original_corner_vertical_true_right_inverse_at_original_axis_split
