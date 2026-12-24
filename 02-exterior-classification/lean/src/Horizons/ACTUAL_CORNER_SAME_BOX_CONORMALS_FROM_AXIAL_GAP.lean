import TOD6_HORIZON_ACTUAL_CORNER_SAME_LIP_NORMALS_NOT_PROPORTIONAL_R2
import TOD6_HORIZON_ACTUAL_CORNER_ACTUAL_TRANSVERSE_AXIS_SPLIT

open Set Filter Function Metric
namespace EMClassification
noncomputable section

/-- Same written physical conormal for a graph with the original
time column normalized to one. -/
def originalCornerCommonBoxConormal (D : SpaceModel →L[ℝ] ℝ) :
    (ℝ × SpaceModel) →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ SpaceModel -
    D.comp (ContinuousLinearMap.snd ℝ ℝ SpaceModel)

theorem horizon_corner_same_box_conormals_from_strict_axial_gap
    (p q : SpaceModel →L[ℝ] ℝ) (axis : SpaceModel)
    (hGap : 0 < (p-q) axis) :
    ∀ r : ℝ, originalCornerCommonBoxConormal q ≠ r • originalCornerCommonBoxConormal p := by
  let P := originalCornerCommonBoxConormal p
  let Q := originalCornerCommonBoxConormal q
  have hp : P (1,0) = 1 := by
    change (1:ℝ)-p 0 = 1
    rw [map_zero,sub_zero]
  have hq : Q (1,0) = 1 := by
    change (1:ℝ)-q 0 = 1
    rw [map_zero,sub_zero]
  have hG : P (0,axis) < Q (0,axis) := by
    change (0:ℝ)-p axis < 0-q axis
    change 0 < p axis-q axis at hGap
    linarith only [hGap]
  exact horizon_corner_same_lip_normal_covectors_not_proportional P Q (1,0) (0,axis) hp hq hG

end
end EMClassification
#print axioms EMClassification.horizon_corner_same_box_conormals_from_strict_axial_gap
