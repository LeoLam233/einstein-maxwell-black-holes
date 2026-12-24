import TOD6_OTHER_END_ACTUAL_TRUE_ORBIT_LIP_TANGENT_VIA_LEFT_COORDINATE
import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_LIP_TRACE_GERMS_R6

open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

/-- The fixed linear projection of the same physical lip, taken using
only the original ambient inverse frame and true spatial transverse
right inverse. It reads every original label even before smoothing. -/
theorem actual_corner_same_lip_has_fixed_linear_label_projection
    (D : H.OriginalOneSideCornerJetBox p) :
    let V := OriginalCornerTransversePlane D.axis
    let z := extChartAt STModel p p
    let j := fun y : V => z + D.frame (D.timeActualLip y,D.spatialActualLip y)
    ∃ P : SpaceTimeModel →L[ℝ] V, ∀ y, P (j y-z) = y := by
  intro V z j
  let T := originalCornerTransverseContinuousFrame D.axis D.unit_axis
  let P : SpaceTimeModel →L[ℝ] V :=
    (ContinuousLinearMap.fst ℝ V ℝ).comp
      (T.symm.toContinuousLinearMap.comp ((ContinuousLinearMap.snd ℝ ℝ SpaceModel).comp D.frame.symm.toContinuousLinearMap))
  refine ⟨P,fun y => ?_⟩
  have hP : j y-z = D.frame (D.timeActualLip y,D.spatialActualLip y) := by
    change z + _ - z = _
    abel
  rw [hP]
  change (T.symm ((D.frame.symm (D.frame (D.timeActualLip y,D.spatialActualLip y))).2)).1 = y
  rw [D.frame.symm_apply_apply]
  have hy : D.spatialActualLip y = T (y,D.lip (y:SpaceModel)) := by
    change D.lip (y:SpaceModel) • D.axis+(y:SpaceModel) = (y:SpaceModel)+D.lip (y:SpaceModel) • D.axis
    exact add_comm _ _
  rw [hy,T.symm_apply_apply]

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.actual_corner_same_lip_has_fixed_linear_label_projection