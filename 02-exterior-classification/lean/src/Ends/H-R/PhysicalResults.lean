import TOD6_OTHER_END_ACTUAL_C30R_EVERY_ORIGINAL_STATIONARY_ORBIT_IN_THE_ENTIRE_OUTER_COMMUNICATION_DOMAIN_INTERSECTS_THE_SAME_DISTINGUISHED_SMOOTH_ACAUSAL_SECTION_FROM_THE_ORIGINAL_CUT_BY_THE_SIGNED_DEGREE_AT_ITS_OWN_TARGET_TEST_R2
import C30RSeatEndsFiniteInner
open Set Filter Function Metric
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification Tod4 Tod3.RestHarmonic Tod3.SpinClifford MeasureTheory
open scoped Matrix BigOperators
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

/-- Unabridged same-section integral, orientation and chart declaration;
this proposition is an output, not a supplied degree axiom. -/
def ExactOriginalOrientedDegree
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H) : Prop :=
    let G:=R.sectionSet;let Q:=OrbitSpace H.flow H.outside
    let π:=fun v:G=>H.actualOrbitProjection v.val
    letI : Nonempty G := ⟨⟨R.nonempty.choose,R.nonempty.choose_spec⟩⟩
    ∃(B B':ActualSpatialMetricAtlas G)(ε:G→ℝ)(E:Set (OpenPartialHomeomorph Q SpaceModel)),
      (∀p,ε p*ε p=1) ∧ (∀p,B.metric p=restMassActualNativeSpatialSectionPull ((fun v:G=>v.val.val)∘(B.chart p).symm) H.g) ∧
      (∀p y,B'.metric p y=B.metric p (ε p • y)) ∧ (∀p y,(B'.chart p).symm y=(B.chart p).symm (ε p • y)) ∧
      (∀p q v,v∈(B'.chart p).source∩(B'.chart q).source→0<(actualSpatialJacobian (B'.transition p q) (B'.chart p v)).det)∧
      (∃(o:ActualOrientationOn H.outside)(s:(ℝ×Q)≃H.actualOutsideOpen)
          (P:RestActualSpatialSectionCoordinates B (fun v:G=>v.val.val) H.outside),
        (∀t q,H.actualOrbitProjection (s (t,q))=q)∧
        (∀t q,(s (t,q)).val=H.flow.eval t (s (0,q)).val)∧
        (∀p,ε p=P.futurePhysicalSign o p (B.chart p p))∧
        (∀p y,y∈(B.chart p).target→(P.futureFrameAt p y).det≠0)∧
        (∀e∈E,∀y∈(e:OpenPartialHomeomorph Q SpaceModel).target,
          restMassActualNativeSectionPointSign H o ((fun q:Q=>(s (0,q)).val)∘e.symm) y=1)∧
        ∀e∈E,∀p,ContDiffOn ℝ ∞ (actualOriginalProjectionWriting B' (e∘π) p)
          (actualOriginalLocalProjectionChartDomain B' (π ⁻¹' e.source) p))∧
      (∀q:Q,∃e∈E,q∈e.source)∧
      (∀c∈E,∀e∈E,let F:=c.symm.trans e
        ContDiffOn ℝ ∞ F F.source∧∀x∈F.source,0<(actualSpatialJacobian F x).det)∧
      ∀q:Q,∀e∈E,q∈(e:OpenPartialHomeomorph Q SpaceModel).source→
        ∃O:Set SpaceModel,IsOpen O ∧ e q∈O ∧ O⊆e.target ∧
          ∀(f:SpaceModel→ℝ)(K:Set SpaceModel),ContDiff ℝ ∞ f→IsCompact K→K⊆O→(∀z∉K,f z=0)→
            (∫v,actualOriginalProjectionLocalSignedScalar B' π e f v ∂B'.volume)=∫z,f z

/-- The cofinal compact core is exactly the manuscript's finite-end
hypothesis.  No extra choice of far spatial label, volume structure, AF
end, section, compact-support test or quotient end enumeration is assumed. -/
theorem from_original_finite_end_hypothesis (H:ClassificationInput (M:=M) (S:=S))
    (hc:H.OriginalMarkedCofinalCore) :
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
        ∀ e:InnerEnds H.flow H.outside d,∃ l:edgeOf R.sectionSet,∀K,
          l.val∈limitsOver R.sectionSet (e.val.side K) := by
  classical
  let _ : T2Space M := H.hausdorff
  let _ : SecondCountableTopology M := H.secondCountable
  let _ : MeasurableSpace M := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  obtain ⟨z,hz⟩ := NormedSpace.exists_lt_norm ℝ SpaceModel H.R
  let z₀:H.FarLabel := ⟨z,hz⟩
  obtain ⟨R⟩ := H.the_one_original_raw_marked_section_itself_has_all_the_physical_inputs_to_signed_degree_including_its_true_interior_finite_labels_and_distinguished_remote_sheet hc z₀
  have onto := R.every_original_stationary_orbit_in_the_full_exterior_has_an_actual_point_on_this_same_smooth_cooriented_section
  obtain ⟨d,isAF⟩ := H.actualDistinguishedOrbitEnd
  refine ⟨R,
    R.the_same_original_physical_section_has_local_signed_degree_one_against_all_compact_top_tests_in_every_true_positively_oriented_orbit_room_with_identical_source_and_target_spacetime_orientations_and_all_smooth_raw_projection_readers,
    onto,d,isAF,finite_number_of_inner_ends R onto d isAF,?_⟩
  intro e
  obtain ⟨l,seen,out,read⟩ := end_has_physical_trace_on_the_same_edge R onto d e.val isAF e.property
  exact ⟨⟨l,seen,out⟩,read⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.from_original_finite_end_hypothesis
