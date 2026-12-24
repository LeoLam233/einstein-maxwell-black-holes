import TOD6_OTHER_END_ACTUAL_C30R_THE_GENUINE_LOCAL_ORIGIN_FROM_THE_TRUE_FINITE_SPACELIKE_EDGE_IS_A_HOMEOMORPHISM_ONTO_AN_OPEN_PATCH_OF_THE_SEPARATED_BIFURCATION_SURFACE_AND_IS_READ_BY_BOTH_PHYSICAL_MAXIMAL_RAYS
import TOD6_OTHER_END_ACTUAL_C30R_EACH_ACTUAL_SEPARATED_BIFURCATION_POINT_OWNS_ONE_BOTH_AXIS_PHYSICAL_NORMALIZATION_IN_THE_VERY_SAME_PERSISTENT_LABEL_WINDOW_FOR_THAT_EXTERIOR_SIDE
import TOD6_OTHER_END_ACTUAL_C30R_THE_PERSISTENT_ORIGINAL_SELECTED_SIDE_LIFTS_A_TRUE_PHYSICAL_EDGE_HOMEOMORPHISM_AND_ALL_OF_ITS_INTRINSIC_POINTWISE_GENERATOR_INCIDENCE_WITH_THE_EXACT_PAIRED_ORIGIN
import TOD6_OTHER_END_ACTUAL_C30R_A_TRUE_LOCAL_EDGE_CHART_WITH_ANY_PHYSICAL_GENERATOR_ORIGIN_RELATION_TRANSFERS_TO_THE_ACTUAL_DISTINGUISHED_SEPARATED_FINITE_FACE_FROM_ITS_REAL_SET_GERM_AT_THE_BASE_LABEL
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_FINITE_FACE_OF_THE_SECTION_SMOOTHED_IN_ITS_OWN_ARBITRARY_REAL_TEMPORAL_CHART_SUPPLIES_THE_TWO_NATIVE_CORNER_CUT_JETS_AND_GRAPH_GERM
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

namespace ClassificationInput
variable [MeasurableSpace M][BorelSpace M]
theorem the_distinguished_finite_edge_in_the_actual_smoothed_section_has_at_each_true_double_label_a_local_homeomorphism_to_the_separated_bifurcation_surface_taking_each_event_to_the_origin_of_its_genuine_maximal_generators
    (H:ClassificationInput (M:=M) (S:=S))(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))(db:l.point∈H.HplusClosed∩H.HminusClosed)
    (m:M)(ps:l.point∈(extChartAt STModel m).source)(F:OpenPartialHomeomorph (ℝ×SpaceModel) SpaceTimeModel)(h:SpaceModel→ℝ)
    (Γ:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))):
    let p:=l.point;let e:=extChartAt STModel m;let x:=e p;let q:=F.symm x
    let Z:Set (OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)):=OriginalExteriorSideGerm.point ⁻¹' (H.HplusClosed∩H.HminusClosed)
    x∈F.target→q.1=h q.2→ContDiffAt ℝ ∞ F.symm x→ContDiffAt ℝ ∞ h q.2→
    ∀c>0,(∀v:SpaceTimeModel,‖v‖=1→chartB (coordTensor H.g m) x v v≤0→chartB (coordTensor H.g m) x v (writtenTime H.timeDirection m x)≤0→
      let a:=fderiv ℝ F.symm x v;c≤a.1-fderiv ℝ h q.2 a.2)→
    let K:Set M:={y|∃u:SpaceModel,(h u,u)∈F.source ∧ F (h u,u)=e y}
    (∀ᶠ n in 𝓝 l,n∈Γ↔n.point∈K∩(H.HplusClosed∪H.HminusClosed))→
    ∃A:H.ActualDoubleAxisMark l,let D:=A.room;let X:=OriginalCornerTransversePlane D.axis; let I:=𝓘(ℝ,X×ℝ)
      ∃(G:D.ActualPhysicalFootChart true A.side)(N:D.ActualPhysicalFootChart false A.side)(U:Set Γ)(V:Set Z),
        IsOpen U ∧ IsOpen V ∧ ∃j:U≃ₜV,(∃u:U,u.val.val=l ∧ (j u).val.val=l) ∧
        ∀u:U,let q:=u.val.val.point;let o:=(j u).val.val
          (q∈H.HplusClosed→H.OriginalSignedCutRayOrigin true (q,mfderiv I STModel G.flow (G.read q) ((0:X),1)) o ∧ D.actualDoubleAngle o.point=(G.read q).1) ∧
          (q∈H.HminusClosed→H.OriginalSignedCutRayOrigin false (q,mfderiv I STModel N.flow (N.read q) ((0:X),1)) o ∧ D.actualDoubleAngle o.point=(N.read q).1) ∧
          (q∈H.HplusClosed∩H.HminusClosed→ o.point=q ∧ o.germ=𝓝[A.side] q):=by
  classical
  intro p e x q Z tx level fC hC c cp cone K actual
  obtain ⟨A,W,wo,wp,lo,ll,Win,read,_⟩:=H.the_registered_original_double_axis_mark_and_the_open_separated_side_window_can_always_be_chosen_to_use_the_identical_original_physical_room_and_DOC_representative l db.1 db.2
  refine ⟨A,?_⟩
  intro D X I
  obtain ⟨θ,rz,sm,up,down,_,real⟩:=D.the_actual_smoothed_finite_face_defined_in_its_own_original_temporal_chart_drives_both_true_corner_clock_roots_without_recentering_that_chart A.orientation m ps F h tx level fC hC c cp cone
  have pos:0<fderiv ℝ θ (extChartAt STModel p p) (D.nativeCornerSheetNullAxis D.upperSpatialContinuation 0):=by rw [up];norm_num
  obtain ⟨G,N,O,C,oo,co,j,⟨o,op,ol⟩,paid⟩:=A.sending_a_true_finite_spacelike_section_event_to_its_actual_separated_corner_origin_is_a_homeomorphism_between_open_neighborhoods_and_uses_the_original_maximal_generators_of_both_closed_faces l db K θ rz sm pos down real
  let Y:=OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
  let π:Y→M:=OriginalExteriorSideGerm.point
  let Z' :=π ⁻¹' (K∩(H.HplusClosed∪H.HminusClosed))
  let R:=fun (v:Z)(q:M)=>
    (q∈H.HplusClosed→H.OriginalSignedCutRayOrigin true (q,mfderiv I STModel G.flow (G.read q) ((0:X),1)) v.val ∧ D.actualDoubleAngle v.val.point=(G.read q).1) ∧
    (q∈H.HminusClosed→H.OriginalSignedCutRayOrigin false (q,mfderiv I STModel N.flow (N.read q) ((0:X),1)) v.val ∧ D.actualDoubleAngle v.val.point=(N.read q).1) ∧
    (q∈H.HplusClosed∩H.HminusClosed→v.val.point=q ∧ v.val.germ=𝓝[A.side] q)
  have center:(j.symm (j o)).val.val=π l:=by rw [j.symm_apply_apply];exact op
  have cell(v:C):R v.val (j.symm v).val.val:=by
    have pay:=paid (j.symm v)
    simpa only [j.apply_symm_apply] using pay
  obtain ⟨B,S,bo,so,j₀,⟨z,zr,ev⟩,wire⟩:=a_physical_homeomorphism_chart_with_any_intrinsic_generator_incidence_lifts_to_the_true_selected_separated_edge_preserving_that_incidence_and_the_exact_paired_base_label π l A.side W K H.HplusClosed H.HminusClosed (OriginalExteriorSideGerm.sideWindow W A.side) wo wp lo ll Win read R C O co oo j.symm (j o) center cell
  have keep:∀ᶠ q in 𝓝 l,q∈Z'↔q∈Γ:=actual.mono (fun _ h=>h.symm)
  obtain ⟨V,U,vo,uo,k,⟨a,az,ka⟩,all⟩:=the_homeomorphism_of_an_extended_spacelike_graph_transfers_with_its_whole_original_generator_origin_relation_to_the_selected_separated_finite_face_using_only_the_equality_of_the_two_set_germs Z' Γ l keep (fun t s=>R t (π s)) B S bo so j₀ z ev wire
  have al:a.val.val=l:=(congrArg Subtype.val (az.trans zr)).trans ol
  refine ⟨G,N,U,V,uo,vo,k.symm,⟨k a,ka,?_⟩,?_⟩
  · simpa only [k.symm_apply_apply] using al
  · intro v
    have got:=all (k.symm v)
    simpa only [k.apply_symm_apply] using got
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_distinguished_finite_edge_in_the_actual_smoothed_section_has_at_each_true_double_label_a_local_homeomorphism_to_the_separated_bifurcation_surface_taking_each_event_to_the_origin_of_its_genuine_maximal_generators
