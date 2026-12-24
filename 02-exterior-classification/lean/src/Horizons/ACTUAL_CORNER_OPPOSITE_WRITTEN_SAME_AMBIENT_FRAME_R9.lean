import TOD6_HORIZON_ACTUAL_CORNER_ONE_SIDE_JET_BOX_ORIGINAL_PHYSICAL_HOMEOMORPH_R6
import TOD6_HORIZON_ACTUAL_CORNER_OPPOSITE_TRANSVERSE_SAME_VECTOR_R2

open Set Filter Function
open scoped Topology Manifold
namespace EMClassification
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]
  [MeasurableSpace M] [BorelSpace M]
namespace ClassificationInput.OriginalOneSideCornerJetBox
variable {H : ClassificationInput (M:=M) (S:=S)} {p : M}

def originalCornerNegRealEquiv : ℝ ≃L[ℝ] ℝ where
  toFun x := -x
  invFun x := -x
  left_inv x := neg_neg x
  right_inv x := neg_neg x
  map_add' x y := by simp [add_comm]
  map_smul' a x := by change -(a*x) = a*(-x); rw [mul_neg]
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

def originalCornerOppositeWrittenFrame
    (U D : H.OriginalOneSideCornerJetBox p) (he : D.axis = -U.axis) :
    ((OriginalCornerTransversePlane U.axis × ℝ) × ℝ) ≃L[ℝ]
      ((OriginalCornerTransversePlane D.axis × ℝ) × ℝ) :=
  (((originalCornerOppositeTransverse U.axis D.axis he).prodCongr originalCornerNegRealEquiv).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ))

omit [MeasurableSpace M] [BorelSpace M] in
theorem original_corner_opposite_written_frame_reads_same_ambient
    (U D : H.OriginalOneSideCornerJetBox p) (hF : U.frame = D.frame) (he : D.axis = -U.axis)
    (w : (OriginalCornerTransversePlane U.axis × ℝ) × ℝ) :
    D.sameBoxOriginalSpatialTimeFrame (U.originalCornerOppositeWrittenFrame D he w) =
      U.sameBoxOriginalSpatialTimeFrame w := by
  rw [D.same_box_original_spatial_time_frame_reads_coordinates,U.same_box_original_spatial_time_frame_reads_coordinates]
  let W := originalCornerOppositeTransverse U.axis D.axis he w.1.1
  change D.frame (w.2,(W:SpaceModel)+(-w.1.2) • D.axis) =
    U.frame (w.2,(w.1.1:SpaceModel)+w.1.2 • U.axis)
  have hW : (W:SpaceModel) = (w.1.1:SpaceModel) :=
    original_corner_opposite_transverse_same_vector U.axis D.axis he w.1.1
  rw [hW,he,neg_smul,smul_neg,neg_neg,hF]

omit [MeasurableSpace M] [BorelSpace M] in
theorem original_corner_opposite_written_frame_reads_same_physical_point
    (U D : H.OriginalOneSideCornerJetBox p) (hF : U.frame = D.frame) (he : D.axis = -U.axis)
    (w : (OriginalCornerTransversePlane U.axis × ℝ) × ℝ) :
    D.sameBoxOriginalWrittenToPhysical (U.originalCornerOppositeWrittenFrame D he w) =
      U.sameBoxOriginalWrittenToPhysical w := by
  rw [D.same_box_original_written_to_physical_exact,U.same_box_original_written_to_physical_exact,
    U.original_corner_opposite_written_frame_reads_same_ambient D hF he]

end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_opposite_written_frame_reads_same_ambient
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.original_corner_opposite_written_frame_reads_same_physical_point
