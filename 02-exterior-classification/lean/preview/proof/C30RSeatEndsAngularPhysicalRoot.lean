import C30RSeatEndsPhysicalResults
import C30RSeatEndsComponentMap
import TOD6_OTHER_END_ACTUAL_C30R_THE_SINGLE_PHYSICAL_SECTION_FROM_THE_RAW_MARKED_CUT_OWNS_A_FINITE_ATLAS_OF_CENTERED_TWO_DISKS_ON_ITS_ENTIRE_SEPARATED_FINITE_EDGE_WITH_THE_GENUINE_WRITER_AND_READER_ON_EACH_CHART
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- All true inner ends are read, in one finite original angular disk
atlas, on the very same cooriented section on which the signed degree is
one.  This is a surjection from physical components, not an assertion
that its fibers are already singletons or that their tubes are regular. -/
theorem original_degree_and_all_inner_ends_in_one_physical_angular_atlas
    (H:ClassificationInput (M:=M) (S:=S)) (hc:H.OriginalMarkedCofinalCore) :
    letI : T2Space M := H.hausdorff
    letI : SecondCountableTopology M := H.secondCountable
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∃ R:OriginalC30RSignedDegreeSection H,
      ExactOriginalOrientedDegree R ∧
      Surjective (fun p:R.sectionSet=>H.actualOrbitProjection p.val) ∧
      ∃ d:TopologicalEnd (OrbitSpace H.flow H.outside),
        IsDistinguishedOrbitEnd H.flow H.outside H.selectedEnd.ι d ∧
        Finite (InnerEnds H.flow H.outside d) ∧
        ∃ (f:edgeComponents R.sectionSet → InnerEnds H.flow H.outside d)
          (D:∀l:edgeOf R.sectionSet,ActualDistinguishedSectionFiniteDisk R.sectionSet l)
          (A:ChartedSpace LabelPlane (edgeOf R.sectionSet))(t:Finset (edgeOf R.sectionSet)),
          Surjective f ∧
          (∀ l, A.chartAt l=(D l).chart) ∧
          (∀ l, ∃ j∈t,l∈(D j).chart.source) ∧
          (∀ c (l:edgeOf R.sectionSet),l∈c.val → ∀ K,l.val∈limitsOver R.sectionSet ((f c).val.side K)) ∧
          ∀ e:InnerEnds H.flow H.outside d, ∃ c:edgeComponents R.sectionSet,
            f c=e ∧ c.val.Nonempty ∧ IsCompact c.val ∧ IsConnected c.val ∧ IsClopen c.val := by
  classical
  let _ : T2Space M := H.hausdorff
  let _ : SecondCountableTopology M := H.secondCountable
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨R,deg,onto,d,isAF,fin,_⟩ := from_original_finite_end_hypothesis H hc
  obtain ⟨f,sur,read⟩ := finite_components_map_onto_all_actual_inner_ends R onto d isAF
  obtain ⟨D,A,t,angle,cov,_,components⟩ := H.the_same_R20_section_has_finite_angular_disk_atlas R
  refine ⟨R,deg,onto,d,isAF,fin,f,D,A,t,sur,angle,cov,read,?_⟩
  intro e
  obtain ⟨c,eq⟩ := sur e
  obtain ⟨l,cl⟩ := c.property
  obtain ⟨op,compact,con⟩ := components l
  exact ⟨c,eq,cl ▸ con.nonempty,cl ▸ compact,cl ▸ con,cl ▸ op⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.original_degree_and_all_inner_ends_in_one_physical_angular_atlas
