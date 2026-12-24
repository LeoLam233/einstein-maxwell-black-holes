import C30RSeatEndsRindlerFourAtlas
import C30RSeatEndsOriginalSignedMarks
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_RAW_REGISTERED_SEPARATED_CORNER_HAS_AN_ACTUAL_SMOOTH_ANGULAR_COORDINATE_HOMEOMORPHIC_ONTO_AN_OPEN_SET_OF_THE_FULL_SEPARATED_DOUBLE_LOCUS_WITH_EXACT_POINT_AND_SIDE_READS_AT_EVERY_ANGLE_R5
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

def doubleEdgeOf {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H) :
    Set (edgeOf R.sectionSet) := {l|l.val.point∈H.HplusClosed∩H.HminusClosed}
def originalDoubleInclusion {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (l:doubleEdgeOf R):H.originalPhysicalSeparatedDoubleSurface:=⟨l.val.val,l.property⟩

structure OneOriginalMaterialDoubleRoom {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (i:doubleEdgeOf R) where
  mark:H.ActualDoubleAxisMark i.val.val
  action:PhysicalCornerStationaryActionOn (edgeOf R.sectionSet) mark
  clocks:ExactTranslatedClockInThePhysicalCorner mark
  metric:MaterialFourRindlerAtlas mark
  trace:mark.room.samePhysicalRegularMaximalSectionMarkedFaceRead mark.side
  source:Set (OriginalCornerTransversePlane mark.room.axis)
  target:Set H.originalPhysicalSeparatedDoubleSurface
  openSource:IsOpen source
  openTarget:IsOpen target
  origin:(0:OriginalCornerTransversePlane mark.room.axis)∈source
  center:originalDoubleInclusion R i∈target
  angle:source≃ₜtarget
  physical:∀y:source,(angle y).val.val.point=mark.room.actualAngularLipImmersion y.val ∧
    (angle y).val.val.germ=𝓝[mark.side] (mark.room.actualAngularLipImmersion y.val) ∧
    mark.room.actualDoubleAngle (angle y).val.val.point=y.val
  inverse:∀l:target,(angle.symm l).val=mark.room.actualDoubleAngle l.val.val.point

/-- All true doubled edge labels of the one section are covered by
finitely many material angular rooms on the actual separated double surface.
The finite family retains signs, side germs, positive physical metric,
the true translated normal clocks and tensor traces at its registered centres. -/
theorem all_original_double_labels_of_the_same_section_admit_a_finite_material_stationary_Rindler_cover
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H) :
    ∃(D:∀l:doubleEdgeOf R,OneOriginalMaterialDoubleRoom R l)(t:Finset (doubleEdgeOf R)),
      ∀l:doubleEdgeOf R,∃i∈t,originalDoubleInclusion R l∈(D i).target := by
  classical
  have existRoom(i:doubleEdgeOf R):Nonempty (OneOriginalMaterialDoubleRoom R i):=by
    obtain ⟨A,act,_,clock,trace⟩:=one_and_the_same_original_corner_mark_has_exact_transported_time_and_radius_readings_its_two_normal_model_and_four_physical_traces R i.val i.property
    obtain ⟨O,C,oo,oz,co,cz,σ,both,back⟩:=A.the_selected_corner_angle_is_a_homeomorphism_onto_a_relatively_open_neighborhood_of_the_entire_separated_double_stratum_not_only_an_injective_map_into_its_projected_physical_image i.val.val i.property
    exact ⟨⟨A,act,clock,one_registered_physical_corner_owns_its_smooth_Fin_four_Rindler_matrix_in_one_open_ambient_room A,trace,O,C,oo,co,oz,cz,σ,both,back⟩⟩
  let D:=fun i:doubleEdgeOf R=>Classical.choice (existRoom i)
  let j:=originalDoubleInclusion R
  have jc:Continuous j:=(continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  let E:=edgeOf R.sectionSet
  let _ :CompactSpace E:=isCompact_iff_compactSpace.mp R.mixed.1
  let π:E→M:=fun l=>l.val.point
  have pc:Continuous π:=OriginalExteriorSideGerm.point_continuous.comp continuous_subtype_val
  have cl:IsClosed (doubleEdgeOf R):= (show IsClosed (H.HplusClosed∩H.HminusClosed) from isClosed_frontier.inter isClosed_frontier).preimage pc
  let _ :CompactSpace (doubleEdgeOf R):=isCompact_iff_compactSpace.mp cl.isCompact
  let U:=fun i:doubleEdgeOf R=>j⁻¹'(D i).target
  have cov:(univ:Set (doubleEdgeOf R))⊆⋃i,U i:=fun x _=>mem_iUnion.mpr ⟨x,(D x).center⟩
  obtain ⟨t,pay⟩:=(isCompact_univ:IsCompact (univ:Set (doubleEdgeOf R))).elim_finite_subcover U (fun i=>(D i).openTarget.preimage jc) cov
  refine ⟨D,t,?_⟩
  intro l
  obtain ⟨i,hit,hi⟩:=mem_iUnion₂.mp (pay (mem_univ l))
  exact ⟨i,hit,hi⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.all_original_double_labels_of_the_same_section_admit_a_finite_material_stationary_Rindler_cover
