import TOD6_HORIZON_ACTUAL_CORNER_SAME_BOX_CONORMALS_FROM_AXIAL_GAP

open Set Filter Function
open scoped Topology
namespace EMClassification
noncomputable section

abbrev CornerAmbientCovector := SpaceTimeModel →L[ℝ] ℝ

/-- The physical conormal in the chart of the ambient metric, not
in an independently chosen frame. -/
def originalCornerAmbientConormal
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (D : SpaceModel →L[ℝ] ℝ) :
    CornerAmbientCovector :=
  (originalCornerCommonBoxConormal D).comp L.symm.toContinuousLinearMap

theorem original_corner_ambient_conormal_as_continuous_affine
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) :
    Continuous (originalCornerAmbientConormal L) := by
  let F := (ContinuousLinearMap.fst ℝ ℝ SpaceModel).comp L.symm.toContinuousLinearMap
  let S := (ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp L.symm.toContinuousLinearMap
  have h : originalCornerAmbientConormal L = fun D => F-D.comp S := by
    funext D
    ext x
    rfl
  rw [h]
  exact continuous_const.sub (((ContinuousLinearMap.compL ℝ SpaceTimeModel SpaceModel ℝ).flip S).continuous)

theorem original_corner_ambient_conormal_reads_physical_columns
    (L : (ℝ × SpaceModel) ≃L[ℝ] SpaceTimeModel) (D : SpaceModel →L[ℝ] ℝ)
    (e : SpaceModel) :
    originalCornerAmbientConormal L D (L (1,0)) = 1 ∧
      originalCornerAmbientConormal L D (L (0,e)) = -D e := by
  unfold originalCornerAmbientConormal
  simp [originalCornerCommonBoxConormal]

end
end EMClassification
#print axioms EMClassification.original_corner_ambient_conormal_as_continuous_affine
#print axioms EMClassification.original_corner_ambient_conormal_reads_physical_columns
