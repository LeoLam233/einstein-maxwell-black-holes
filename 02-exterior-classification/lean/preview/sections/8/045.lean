import TOD4_TOD5_S1_ACTUAL_THE_ORIGINAL_C30R_COMPACT_CUT_YIELDS_ONE_DISTINGUISHED_ACAUSAL_SECTION_WITH_ITS_TRUE_FINITE_LABELS_R20
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_NEW_ACAUSAL_SECTION_PROJECTS_HOMEOMORPHICALLY_ON_THE_WHOLE_SUFFICIENTLY_REMOTE_ORIGINAL_ORBIT_PATCH_WITH_EXACTLY_ONE_TRANSVERSE_FUTURE_POSITIVE_BRANCH_AND_ITS_UNCHANGED_OLD_TAIL_INVERSE_R4
import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_FITTED_NATIVE_CUT_OF_THE_ORIGINAL_RADIAL_TRUNCATION_PRODUCES_ONE_COMPACT_MIXED_EDGE_WITH_ALL_ITS_INTRINSIC_MARKS_AND_BOTH_CORNER_AXES_ON_ITS_OWN_SELECTED_SMOOTH_PHYSICAL_SECTION
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_GENUINE_NONEMPTY_CLOSED_ACAUSAL_SECTION_IN_THE_ORIGINAL_DOC_PROJECTS_PROPERLY_AND_ITS_TRUE_FINITE_FACE_LIMITS_FORCE_THE_BALANCED_REFERENCE_COLLAR_TO_ESCAPE_ALL_QUOTIENT_COMPACTS_UNIFORMLY_R2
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

open Tod4
variable [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
/-- The reference cut for degree is one concrete subset of the original exterior.
Its conormals, end branch and mixed finite marks refer to that very subset. -/
structure OriginalC30RSignedDegreeSection (H:ClassificationInput (M:=M) (S:=S)) where
  R:ℝ
  sectionSet:Set H.outside
  past:Set H.outside
  future:Set H.outside
  radius:H.R<R
  tail:(Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R⊆sectionSet
  nonempty:sectionSet.Nonempty
  connected:IsPreconnected sectionSet
  closed:IsClosed sectionSet
  acausal:∀u v:H.outside,u∈sectionSet→v∈sectionSet→CausalIn H.g H.timeDirection H.outside u v→u=v
  clock:∀u∈sectionSet,ActualS1LocalPhysicalSideClock H past future u
  interior:∀u∈sectionSet,ActualS1CoorientedInteriorPhysicalGerm H sectionSet u
  proper:IsProperMap (fun z:sectionSet=>H.actualOrbitProjection z.val)
  mixed:ActualS1CompleteMarkedMixedFiniteEdge H sectionSet
  compactRemainder:IsCompact (closure (actualS1OriginalInteriorLabels H
     (sectionSet\((Subtype.val:H.outside→M) ⁻¹' endTail H.selectedEnd.ι R))))
  remote:let π:=fun p:sectionSet=>H.actualOrbitProjection p.val
    let A:Set H.FarLabel:={y|R<‖y.val‖}
    let V:=H.actualTailQuotient '' A
    IsOpen V ∧ V.Nonempty ∧ IsOpen (π ⁻¹' V) ∧
    ∃T:(π ⁻¹' V)≃ₜV,(∀w,(T w).val=π w.val) ∧
      (∀y∈A,∀q:V,q.val=H.actualTailQuotient y→(T.symm q).val.val=(H.actualTailCut y).val) ∧
      ∀w:π ⁻¹' V,FutureTimelike H.g H.timeDirection w.val.val.val (H.T w.val.val.val) ∧
        ∃(N:Set M)(d:M→ℝ),IsOpen N∧w.val.val.val∈N∧d w.val.val.val=0∧
          ContMDiffOn STModel RModel 1 d N∧
          (∀y:H.outside,y.val∈N→(d y.val<0↔y∈past)∧(0<d y.val↔y∈future))∧
          (0:ℝ)<(mfderiv STModel RModel d w.val.val.val (H.T w.val.val.val):ℝ)

theorem ClassificationInput.the_one_original_raw_marked_section_itself_has_all_the_physical_inputs_to_signed_degree_including_its_true_interior_finite_labels_and_distinguished_remote_sheet
    (H:ClassificationInput (M:=M) (S:=S))(core:H.OriginalMarkedCofinalCore)(z₀:H.FarLabel):
    Nonempty (OriginalC30RSignedDegreeSection H):=by
  obtain ⟨R,Tail,G,P,F,deep,tail,keep,pc,cl,_,_,ac,k,clocks,interior,ec,_,faces⟩:=
    H.actualS1_the_raw_original_marked_cut_produces_its_one_distinguished_acausal_section_with_true_finite_defining_germs_and_open_smooth_interior core z₀
  subst Tail
  obtain ⟨w,hw⟩:=NormedSpace.exists_lt_norm ℝ SpaceModel R
  let w₀:H.FarLabel:=⟨w,deep.trans hw⟩
  have ne:G.Nonempty:=⟨(H.actualTailCut w₀).val,keep ⟨w,hw,(H.actualTailCut_val w₀).symm⟩⟩
  obtain ⟨op,nv,oi,_,T,proj,inv,positive⟩:=
    H.every_whole_selected_remote_patch_of_the_new_unchanged_acausal_cut_has_just_one_original_stationary_projection_branch_with_its_actual_positive_side_clock G P F R deep keep ac clocks
  exact ⟨⟨R,G,P,F,deep,keep,ne,pc,cl,ac,clocks,interior,
    H.every_real_nonempty_closed_acausal_section_of_the_original_DOC_has_proper_projection_to_the_stationary_orbit_space G cl ne ac,
    H.actual_all_complete_native_finite_face_germs_of_one_actual_acausal_cut_give_its_intrinsic_mixed_edge G ac ec faces,
    k,op,nv,oi,T,proj,inv,positive⟩⟩
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_one_original_raw_marked_section_itself_has_all_the_physical_inputs_to_signed_degree_including_its_true_interior_finite_labels_and_distinguished_remote_sheet
