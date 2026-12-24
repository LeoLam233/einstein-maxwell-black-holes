import C30RSeatEndsOneObserverRoom
import C30RSeatEndsObserverStatement
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

theorem the_original_R20_angle_recipient_and_the_global_physical_observer_give_one_smooth_actual_affine_receipt_in_every_true_ordinary_chart
    {H:ClassificationInput (M:=M) (S:=S)}(S₁:OriginalC30RSignedDegreeSection H) : OriginalObserverAngularClockStatement S₁ :=by
  classical
  unfold OriginalObserverAngularClockStatement
  let C:=edgeOf S₁.sectionSet
  obtain ⟨F,fc,idF,groupF,_,exactP⟩:=the_full_R20_edge_has_an_intrinsic_all_time_action_and_exactly_one_physical_angular_recipient_across_any_number_of_axis_changes S₁
  refine ⟨F,fc,idF,groupF,fun k mk s x=>((exactP k k mk mk s x).1 (F s x)).mpr rfl,?_⟩
  intro b Q
  let C₀:=OriginalExteriorSideGerm.point '' C
  have coc:IsCompact C₀:=S₁.mixed.1.image OriginalExteriorSideGerm.point_continuous
  obtain ⟨W,wt,reg,aff⟩:=one_global_physical_observer_gives_the_true_smooth_stationary_affine_germ_for_every_intrinsic_mark_in_every_native_ordinary_chart Q C₀ coc
  refine ⟨W,fun x=>wt _ ⟨x.val,x.property,rfl⟩,reg,?_⟩
  intro k mk L u ord
  exact actual_observer_in_one_R20_native_room S₁ F k mk (fun s x y=>(exactP k k mk mk s x).1 y) b W u ord aff
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_R20_angle_recipient_and_the_global_physical_observer_give_one_smooth_actual_affine_receipt_in_every_true_ordinary_chart
