import C30RSeatEndsEveryGenuineMixedComponentCarriesItsJointlySmoothTrueStationaryAngleActionAndTheVerySameNativeAreaReadersUsedInTheR20BranchIntegral
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]
/-- This is the intrinsic topology of the original separated component. No angular
atlas for the orbit re-cut, nor any global sphere identification, is assumed. -/
theorem the_actual_whole_marked_component_of_the_original_degree_section_is_locally_connected_in_its_own_intrinsic_topology
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet):
 LocallyConnectedSpace ↥c.val:=by
 classical
 obtain ⟨P,k,U,b,uo,du,dyn,all⟩:=
   each_component_of_the_real_mixed_edge_of_R20_has_the_same_smooth_stationary_action_native_metric_charts_in_both_directions_and_signed_recut_density R c.property.choose
 obtain ⟨ch,_,_,_,_⟩:=all c
 letI :ChartedSpace RealAnglePlane ↥c.val:=ch
 exact ChartedSpace.locallyConnectedSpace (H:=RealAnglePlane) ↥c.val
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_actual_whole_marked_component_of_the_original_degree_section_is_locally_connected_in_its_own_intrinsic_topology
