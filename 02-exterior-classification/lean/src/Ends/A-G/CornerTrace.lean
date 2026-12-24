import C30RSeatEndsAngularPhysicalRoot
import TOD6_OTHER_END_ACTUAL_C30R_THE_SUPPLIED_REGISTERED_CORNER_ITSELF_PAYS_THE_COMPLETE_REGULAR_MAXIMAL_FACE_TRACE_AND_FOUR_MIXED_FLUXES_USING_ONLY_ITS_TRUE_EXTERIOR_SIDE_GERM
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- This label comes with its own true two-sided physical corner, orientation,
and all four mixed boundary zero rows. The jet box and its spacetime
germ are outputs. The reading applies to sections satisfying the original
local face conditions; it is not existence of either global maximal graph. -/
theorem original_corner_label_on_the_same_end_has_real_geometric_and_flux_traces
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(db:l.val.point∈H.HplusClosed∩H.HminusClosed) :
    ∃ A:H.ActualDoubleAxisMark l.val,
      A.room.samePhysicalRegularMaximalSectionMarkedFaceRead A.side := by
  obtain ⟨_,_,_,raw⟩ := R.mixed
  obtain ⟨t,y,D,V,U,_,_,_,_,_,_,_,_,double⟩ := raw l
  obtain ⟨A,_,_,_⟩:=double db
  exact ⟨A,A.room.the_supplied_registered_double_label_itself_carries_the_true_zero_trace_spacelike_angular_tangent_inward_side_and_four_electromagnetic_Komar_rows_of_its_regular_maximal_section_without_a_global_subset_condition_on_its_germ_representative l.val A.side A.germ A.sideRead A.orientation⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.original_corner_label_on_the_same_end_has_real_geometric_and_flux_traces
