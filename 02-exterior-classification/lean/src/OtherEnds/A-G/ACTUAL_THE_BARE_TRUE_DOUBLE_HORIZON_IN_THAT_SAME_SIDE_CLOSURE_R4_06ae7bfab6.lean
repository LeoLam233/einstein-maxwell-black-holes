import TOD6_OTHER_END_ACTUAL_IN_THE_CLOSURE_OF_ONE_ORIGINAL_SELECTED_DOUBLE_HORIZON_SIDE_THE_TWO_TRUE_PHYSICAL_HORIZON_EQUATIONS_DETERMINE_PRECISELY_THE_ACTUAL_CORNER_ANGLE_READ_BY_THAT_VERY_NATIVE_FRAME_R3
import TOD6_OTHER_END_ACTUAL_SELECTED_LABEL_EXACT_SIGNED_FUNCTIONS_AND_PREDICATE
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

theorem ClassificationInput.each_genuine_selected_corner_label_owns_its_original_physical_side_and_the_real_native_reader_of_all_its_double_horizon_points_in_its_own_side_closure
    [MeasurableSpace M] [BorelSpace M] (H:ClassificationInput (M:=M) (S:=S)) (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hp:l.point∈H.HplusClosed) (hm:l.point∈H.HminusClosed):
    ∃D:H.OriginalOneSideCornerJetBox l.point,FutureTimelike H.g H.timeDirection l.point (chartBackward l.point l.point (D.frame (1,0))) ∧
      ∃V:Set M,IsOpen V ∧ l.point∈closure V ∧ V⊆H.outside ∧ l.germ=𝓝[V] l.point ∧
      let p:=l.point
      let e:=extChartAt STModel p
      let z:=e p
      let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
      let L:=fun q:M=>(T.symm (D.frame.symm (e q-z)).2).1
      (∀ᶠ q in 𝓝 p,ContMDiffAt STModel 𝓘(ℝ,OriginalCornerTransversePlane D.axis) ∞ L q) ∧
      ∀ᶠ q in 𝓝 p,q∈closure V→q∈H.HplusClosed→q∈H.HminusClosed→q=D.actualAngularLipImmersion (L q):=by
  obtain ⟨D,ft,V,a,b,op,at0,real,side,_,ha,hb,_,_,_,_,_,_,marks⟩:=other_end_actual_selected_corner_keeps_original_side_predicate_and_exact_signed_heights H l hp hm
  let p:=l.point
  let e:=extChartAt STModel p
  let z:=e p
  let T:=originalCornerTransverseContinuousFrame D.axis D.unit_axis
  have signed:∀ᶠ q in 𝓝 p,let r:=D.frame.symm (e q-z)
      q∈V ↔ D.lowerSpatialContinuation r.2<r.1 ∧ r.1<D.upperSpatialContinuation r.2:=by
    filter_upwards [marks] with q m
    rw [m,ha,hb,sub_pos,sub_pos]
  refine ⟨D,ft,V,op,at0,real,side,?_,D.every_double_horizon_point_in_the_closure_of_the_selected_side_is_the_actual_angular_lip_immersion_at_the_angle_read_from_its_original_native_coordinate V signed⟩
  filter_upwards [(chartAt SpaceTimeModel p).open_source.mem_nhds (mem_chart_source SpaceTimeModel p)] with q sq
  let R:=fun t:SpaceTimeModel=>(T.symm (D.frame.symm (t-z)).2).1
  have smooth:ContDiff ℝ ∞ R:=by dsimp [R];fun_prop
  have c:ContMDiffAt STModel STModel ∞ e q:=(contMDiffOn_extChartAt (x:=p)).contMDiffAt ((chartAt SpaceTimeModel p).open_source.mem_nhds sq)
  exact (contMDiffAt_iff_contDiffAt.mpr (smooth.contDiffAt (x:=e q))).comp q c
end
end EMClassification
#print axioms EMClassification.ClassificationInput.each_genuine_selected_corner_label_owns_its_original_physical_side_and_the_real_native_reader_of_all_its_double_horizon_points_in_its_own_side_closure
