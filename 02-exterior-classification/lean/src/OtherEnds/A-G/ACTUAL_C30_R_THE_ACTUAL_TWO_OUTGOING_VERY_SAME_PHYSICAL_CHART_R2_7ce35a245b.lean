import TOD6_OTHER_END_ACTUAL_ON_EACH_ORIGINAL_SELECTED_PHYSICAL_CORNER_THE_FUTURE_UPPER_AND_PAST_LOWER_NULL_AXES_BOTH_ENTER_THE_REAL_POSITIVE_GAP_STRICTLY_AND_ARE_TRANSVERSE_TO_THE_SAME_TRUE_CORNER_SURFACE_R2
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ((⊤ : ENat) : WithTop ENat) M]
  [IsManifold CutModel ((⊤ : ENat) : WithTop ENat) S]

theorem ClassificationInput.OriginalOneSideCornerJetBox.the_actual_written_outgoing_axis_has_strictly_positive_gap_speed_and_the_exact_upper_or_lower_native_graph_speed
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}{p:M}(D:H.OriginalOneSideCornerJetBox p)
    (f:FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))))(up:Bool):
    let G:=coordTensor H.g p;let z:=extChartAt STModel p p;let du:=fderiv ℝ D.upperSpatialContinuation 0;let dl:=fderiv ℝ D.lowerSpatialContinuation 0
    let U:= -chartGradient G (originalCornerAmbientConormal D.frame du) z;let L:= -chartGradient G (originalCornerAmbientConormal D.frame dl) z
    let w:=D.frame.symm (if up then U else -L)
    0<(du-dl) w.2 ∧ w.1=if up then du w.2 else dl w.2:=by
  intro G z du dl U L w
  obtain ⟨_,hi,lo⟩:=D.at_its_true_corner_the_two_outward_null_axes_strictly_increase_the_same_actual_height_gap_instead_of_skimming_the_common_intersection f
  obtain ⟨_,_,ln,un,_,_,qL,qU⟩:=D.actual_corner_continued_height_covectors_are_its_two_signed_null_duals
  cases b:up
  · have b0:originalCornerAmbientConormal D.frame dl L=0:=by
      exact (show originalCornerAmbientConormal D.frame dl L= -(chartB G z L L) from qL L).trans ((congrArg Neg.neg (show chartB G z L L=0 from ln)).trans neg_zero)
    have neg0:originalCornerAmbientConormal D.frame dl (-L)=0:=by rw [map_neg,b0,neg_zero]
    change (D.frame.symm (-L)).1-dl (D.frame.symm (-L)).2=0 at neg0
    simpa only [w,b,Bool.false_eq_true,ite_false] using (show 0<(du-dl) (D.frame.symm (-L)).2 ∧ (D.frame.symm (-L)).1=dl (D.frame.symm (-L)).2 from ⟨lo,sub_eq_zero.mp neg0⟩)
  · have n: -(originalCornerAmbientConormal D.frame du U)=0:=by
      exact (show -(originalCornerAmbientConormal D.frame du U)=chartB G z U U from qU U).trans un
    have n0:originalCornerAmbientConormal D.frame du U=0:=neg_eq_zero.mp n
    change (D.frame.symm U).1-du (D.frame.symm U).2=0 at n0
    simpa only [w,b,ite_true] using (show 0<(du-dl) (D.frame.symm U).2 ∧ (D.frame.symm U).1=du (D.frame.symm U).2 from ⟨hi,sub_eq_zero.mp n0⟩)
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_actual_written_outgoing_axis_has_strictly_positive_gap_speed_and_the_exact_upper_or_lower_native_graph_speed
