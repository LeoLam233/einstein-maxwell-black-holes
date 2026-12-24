import C30RSeatEndsAllActuallySmoothPointsOfAnOriginalFourDimensionalNormalWriterNearItsRegularCenterKeepTheirTrueSmoothSpacetimeInverse
import C30RSeatEndsTheActualObserverGaugedMovingNormalPhaseAndItsOriginalFourDimensionalExponentialAreSmoothOnOneRealOpenMiddleRoomOfTheSameMeasuredAngularBodyR5
import C30RSeatEndsTheActualObserverNormalExponentialOnTheSameMeasuredComponentKeepsTheFullSmoothInverseOfItsTrueFootAtTheOriginalMarkedAngularCenterR2
import C30RSeatEndsTheVerySamePartlyMissingCountedPhysicalTubeOfTheOriginalDegreeSectionHasASmoothBalancedGaugeInItsActualMeasuredAtlasAndTheTwoArmsAndGenuineNormalMiddleOfItsOwnSpacetimeWriter
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
local notation "Ω" => RealAnglePlane
local notation "I₂" => 𝓘(ℝ,Ω)
local notation "L" => (ModelWithCorners.prod I₂ I₂)
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- This is the actual middle writer consumed by the mixed patch gluing.
The radius/angle neighbourhood is common to every derivative order and
the original material tag is unchanged on its entire registered side. -/
theorem the_original_physical_middle_event_writer_of_the_same_marked_partial_component_is_smooth_in_both_directions_on_a_true_open_four_dimensional_neighbourhood_of_the_mark
 {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H)(c:edgeComponents R.sectionSet)
 [ChartedSpace Ω ↥c.val][IsManifold I₂ ∞ ↥c.val]
 (U:Set (edgeOf R.sectionSet))(b:U→H.originalPhysicalSeparatedDoubleSurface)(B:(m:H.originalPhysicalSeparatedDoubleSurface)→H.ActualDoubleAxisMark m.val)
 (h:H.originalPhysicalSeparatedDoubleSurface→ℝ)(tag:↥c.val→H.originalPhysicalSeparatedDoubleSurface)
 (W:Set ↥c.val)(wo:IsOpen W)(wu:∀y∈W,y.val∈U)
 (same:∀y:↥c.val,∀hy:y.val∈U,tag y=b ⟨y.val,hy⟩ ∧ MaterialRoomAt tag y ∧ witnessedPhysicalAngularReader (fun z:↥c.val=>(tag z).val.point) y)
 (obs:∀y∈W,SameOriginalMaterialObserverLegReading H B h (tag y)):
 let F:=partialMaterialMiddleFlight R c U b B h
 ∀x∈W,∀ᶠ z:Ω×↥c.val in 𝓝 (0,x),∃J:OpenPartialHomeomorph (Ω×↥c.val) M,
   z∈J.source ∧ F=ᶠ[𝓝 z] J ∧ ContMDiffAt L STModel ∞ F z ∧ ContMDiffAt STModel L ∞ J.symm (F z):=by
 classical
 intro F x wx
 let C:=↥c.val
 let q:=fun m:H.originalPhysicalSeparatedDoubleSurface=>m.val.point
 let phase:=originalCornerNormalPhase q (fun m=>(B m).gaugedOutgoing (h m)) (fun m=>(B m).gaugedIncoming (h m))
 let Y:=fun z:Ω×C=>H.actualExpBase (phase (tag z.2) z.1.1 z.1.2)
 let z₀:Ω×C:=(0,x)
 have within:∀ᶠ z:Ω×C in 𝓝 z₀,z.2∈W:=continuous_snd.continuousAt.preimage_mem_nhds (wo.mem_nhds wx)
 have orig:F=ᶠ[𝓝 z₀] Y:=by
   filter_upwards [within] with z hz
   have mem:=wu z.2 hz
   have eq:tag z.2=b ⟨z.2.val,mem⟩:=(same z.2 mem).1
   change partialMaterialMiddleFlight R c U b B h z=Y z
   rw [partialMaterialMiddleFlight,dif_pos mem]
   exact congrArg (fun m:H.originalPhysicalSeparatedDoubleSurface=>H.actualExpBase (phase m z.1.1 z.1.2)) eq.symm
 have hyp(y:C)(hy:y∈W):ContinuousAt tag y ∧ ContMDiffAt I₂ STModel ∞ (fun v:C=>(tag v).val.point) y ∧ SameOriginalMaterialObserverLegReading H B h (tag y):=by
   obtain ⟨_,⟨A,ay,act⟩,rd⟩:=same y (wu y hy)
   exact ⟨(A.continuousAt ay).congr act.symm,rd.1,obs y hy⟩
 have fS:∀ᶠ z in 𝓝 z₀,ContMDiffAt L STModel ∞ Y z:=
  the_same_material_exponential_is_smooth_on_a_genuinely_open_four_dimensional_neighbourhood_of_each_middle_zero H B h W wo tag hyp x wx
 obtain ⟨J,jsx,jr,jinv⟩:=the_two_true_observer_normalized_material_legs_and_the_measured_label_at_their_actual_common_foot_have_one_physical_inverse_smooth_in_the_original_four_variables H B h tag x (same x (wu x wx)).2.1 (same x (wu x wx)).2.2 (obs x wx)
 have all:=an_actual_four_dimensional_writer_with_an_inverse_first_jet_at_its_center_and_a_genuinely_smooth_open_forward_room_keeps_its_own_smooth_inverse_at_nearby_points Y z₀ J jsx jr jinv fS
 filter_upwards [all,eventually_eventually_nhds.mpr orig] with z hz eq
 obtain ⟨G,inG,gr,gd,gi⟩:=hz
 have here:F=ᶠ[𝓝 z]Y:=eq
 exact ⟨G,inG,here.trans gr,gd.congr_of_eventuallyEq here,here.self_of_nhds.symm ▸ gi⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_physical_middle_event_writer_of_the_same_marked_partial_component_is_smooth_in_both_directions_on_a_true_open_four_dimensional_neighbourhood_of_the_mark
