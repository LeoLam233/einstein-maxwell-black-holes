import TOD6_OTHER_END_ACTUAL_SELECTED_CORNER_PERSISTENT_EXACT_SIGNS_R2
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_PERSISTENT_SELECTED_SIDE_WINDOW_IS_AN_OPEN_GRAPH_OF_THE_NATIVE_LABEL_PROJECTION_ON_ITS_TRUE_PHYSICAL_CLOSURE_R3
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

theorem ClassificationInput.each_original_selected_double_label_owns_one_and_the_same_open_separated_window_with_its_true_closed_side_section_and_its_two_original_native_null_face_inequalities
    [MeasurableSpace M] [BorelSpace M] (H:ClassificationInput (M:=M) (S:=S))
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hp:l.point∈H.HplusClosed) (hm:l.point∈H.HminusClosed):
    let p:=l.point
    ∃D:H.OriginalOneSideCornerJetBox p,FutureTimelike H.g H.timeDirection p (chartBackward p p (D.frame (1,0))) ∧
      ∃W A:Set M,IsOpen W ∧ p∈W ∧ IsOpen A ∧ p∈closure A ∧ A⊆H.outside ∧ l.germ=𝓝[A] p ∧
        (∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
          q∈A↔D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2) ∧
        let Z:=OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
        let L:Set Z:=OriginalExteriorSideGerm.sideWindow W A
        IsOpen L ∧ l∈L ∧ ∃i:(closure A∩W:Set M)≃ₜL,(∀x:L,(i.symm x).val=x.val.point) ∧
            (∀y:(closure A∩W:Set M),(i y).val.point=y.val ∧ (i y).val.germ=𝓝[A] y.val):=by
  intro p
  obtain ⟨D,fut,W,A,f,g,wo,wp,ao,ap,sub,lg,keep,_,fl,gl,_,_,_,_,_,_,sg⟩:=H.other_end_actual_selected_corner_persistent_side_and_exact_signs l hp hm
  obtain ⟨lo,i,read,write⟩:=the_open_window_of_any_actual_persistent_selected_side_has_its_true_side_label_as_the_unique_pointwise_inverse_to_the_same_original_physical_projection H.outside W A wo ao keep
  have lm:A∈l.germ:=by rw [lg];exact self_mem_nhdsWithin
  refine ⟨D,fut,W,A,wo,wp,ao,ap,sub,lg,?_,lo,⟨wp,lm⟩,i,read,write⟩
  filter_upwards [sg] with q bound
  rw [bound,fl,gl]
  exact and_congr sub_pos sub_pos
end
end EMClassification
#print axioms EMClassification.ClassificationInput.each_original_selected_double_label_owns_one_and_the_same_open_separated_window_with_its_true_closed_side_section_and_its_two_original_native_null_face_inequalities
