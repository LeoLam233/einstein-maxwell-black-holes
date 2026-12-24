import TOD6_OTHER_END_ACTUAL_THE_BARE_TRUE_DOUBLE_HORIZON_LABEL_SUPPLIES_THE_VERY_OPEN_SIDE_OF_ITS_OWN_SEPARATED_GERM_AND_A_SMOOTH_ACTUAL_ANGULAR_READER_FOR_EVERY_LOCAL_DOUBLE_FACE_POINT_IN_THAT_SAME_SIDE_CLOSURE_R4
import TOD6_OTHER_END_ACTUAL_EVERY_POINT_OF_THE_TRUE_COMMON_ANGULAR_LIP_IS_AN_ACTUAL_DOUBLE_HORIZON_EVENT_IN_THE_CLOSURE_OF_THIS_SPECIFIC_SELECTED_OPEN_SIDE_AND_THE_NATIVE_ANGULAR_READER_IS_ITS_LEFT_INVERSE_R4
import TOD6_OTHER_END_ACTUAL_GENUINE_COORDINATE_CHANGES_BETWEEN_TWO_REAL_CORNER_ANGLE_READERS_OF_THE_SAME_SEPARATED_DOUBLE_FACE_ARE_MUTUALLY_SMOOTH_AND_PRESERVE_THE_ACTUAL_SPACETIME_SCREEN_PAIRING_IN_BOTH_SLOTS_R3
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

namespace ClassificationInput.OriginalOneSideCornerJetBox
variable [MeasurableSpace M] [BorelSpace M] {H:ClassificationInput (M:=M) (S:=S)} {p:M}
def actualDoubleAngle (D:H.OriginalOneSideCornerJetBox p) (q:M):OriginalCornerTransversePlane D.axis:=
  ((originalCornerTransverseContinuousFrame D.axis D.unit_axis).symm (D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)).2).1
def actualChosenSideGerm (D:H.OriginalOneSideCornerJetBox p) (side:Set M):Prop:=
  ∀ᶠ q in 𝓝 p,let r:=D.frame.symm (extChartAt STModel p q-extChartAt STModel p p)
    q∈side ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2
theorem the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum
    (D:H.OriginalOneSideCornerJetBox p) (side:Set M) (sr:D.actualChosenSideGerm side):
    let V:=OriginalCornerTransversePlane D.axis;let J:=D.actualAngularLipImmersion;let L:=D.actualDoubleAngle
    J 0=p ∧ L p=0 ∧ (∀ᶠ y in 𝓝 (0:V),ContMDiffAt 𝓘(ℝ,V) STModel ∞ J y ∧ J y∈closure side ∧ J y∈H.HplusClosed ∧ J y∈H.HminusClosed ∧ L (J y)=y) ∧
      ∀ᶠ q in 𝓝 p,ContMDiffAt STModel 𝓘(ℝ,V) ∞ L q ∧ (q∈closure side→q∈H.HplusClosed→q∈H.HminusClosed→J (L q)=q):=by
  intro V J L
  let e:=extChartAt STModel p
  let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
  have sj:=D.the_physical_native_lip_map_and_its_own_actual_metric_are_jointly_smooth_in_one_original_label_germ.1
  have jc:J 0=p:=by
    have t:D.timeActualLip 0=0:=by change D.bPlus (D.spatialActualLip 0)=0;rw [D.spatialActualLip_zero,D.hp0]
    change e.symm (e p+D.frame (D.timeActualLip 0,D.spatialActualLip 0))=p
    rw [t,D.spatialActualLip_zero,←Prod.zero_eq_mk,map_zero,add_zero];exact e.left_inv (mem_extChartAt_source p)
  have lc:L p=0:=by change (T.symm (D.frame.symm (e p-e p)).2).1=0;rw [sub_self,map_zero];change (T.symm (0:SpaceModel)).1=0;rw [map_zero];rfl
  have source:=D.each_point_of_its_real_common_lip_belongs_to_the_closure_of_the_same_selected_side_and_to_both_original_horizons_and_its_native_angle_reads_back_exactly side sr
  have read:=D.every_double_horizon_point_in_the_closure_of_the_selected_side_is_the_actual_angular_lip_immersion_at_the_angle_read_from_its_original_native_coordinate side sr
  refine ⟨jc,lc,sj.and source,?_⟩
  filter_upwards [read,(chartAt SpaceTimeModel p).open_source.mem_nhds (mem_chart_source SpaceTimeModel p)] with q aq sq
  let f:=fun x:SpaceTimeModel=>(T.symm (D.frame.symm (x-e p)).2).1
  have sm:ContDiff ℝ ∞ f:=by dsimp [f];fun_prop
  have ec:ContMDiffAt STModel STModel ∞ e q:=(contMDiffOn_extChartAt (x:=p)).contMDiffAt ((chartAt SpaceTimeModel p).open_source.mem_nhds sq)
  exact ⟨(contMDiffAt_iff_contDiffAt.mpr sm.contDiffAt).comp q ec,fun h hp hm=>(aq h hp hm).symm⟩
end ClassificationInput.OriginalOneSideCornerJetBox
end
end EMClassification
#print axioms EMClassification.ClassificationInput.OriginalOneSideCornerJetBox.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum
