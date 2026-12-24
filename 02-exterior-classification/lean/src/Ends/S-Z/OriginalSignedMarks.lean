import C30RSeatEndsGeometryRoot
import C30RNativeFiniteEdgeSingleMarkedRecutR2
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- A single physical mark on every actual edge label of this cut.
At ordinary labels the outgoing physical ray never returns to the closure
of this very cut, at *any* attained positive affine time. At a double label
this SAME mark is the first true foot phase of its registered corner. -/
theorem the_same_actual_finite_edge_has_one_signed_phase_family_with_no_ordinary_positive_return_and_real_double_feet
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H) :
    let E:=edgeOf R.sectionSet
    ∃k:E→Bool×(M×SpaceTimeModel),H.IntrinsicMixedFiniteSectionMark E k ∧
      ∀l:E,let p:=l.val.point
        (p∉H.HplusClosed∩H.HminusClosed → ∀s∈H.originalCenteredAffineDomain (k l).2,0<s→
          (H.originalCenteredAffinePhase (k l).2 s).1∉closure ((Subtype.val:H.outside→M) '' R.sectionSet)) ∧
        (p∈H.HplusClosed∩H.HminusClosed → ∃A:H.ActualDoubleAxisMark l.val,(k l).2=A.phase true ∧
           A.room.samePhysicalRegularMaximalSectionMarkedFaceRead A.side) := by
  classical
  intro E
  obtain ⟨k,mark,paid⟩:=H.the_whole_actual_finite_edge_owns_a_single_intrinsic_signed_mark_and_reads_ordinary_nonreturn_and_both_double_feet_from_the_true_terminal_selected_side_at_each_given_label R.sectionSet R.acausal
  refine ⟨k,mark,?_⟩
  intro l p
  obtain ⟨_,_,_,raw⟩:=R.mixed
  obtain ⟨t,y,D,V,U,_,_,germ,openU,inU,_,old,_⟩:=raw l
  have pay:=paid l t y D V U germ openU inU old
  refine ⟨pay.1,?_⟩
  intro db
  obtain ⟨A,phase,_⟩:=pay.2 db
  exact ⟨A,phase,A.room.the_supplied_registered_double_label_itself_carries_the_true_zero_trace_spacelike_angular_tangent_inward_side_and_four_electromagnetic_Komar_rows_of_its_regular_maximal_section_without_a_global_subset_condition_on_its_germ_representative l.val A.side A.germ A.sideRead A.orientation⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_same_actual_finite_edge_has_one_signed_phase_family_with_no_ordinary_positive_return_and_real_double_feet
