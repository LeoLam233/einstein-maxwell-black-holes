import C30RSeatEndsTheRealOrdinaryMotionOfTheSameMixedEdgeIsAJointSmoothIsometryOfItsGluedAngularMetricAcrossTimeAndAngleR5
import TOD6_OTHER_END_ACTUAL_LOCAL_SMOOTH_ISOMETRY_OF_THE_TRUE_ANGULAR_METRIC_ON_A_COMPACT_LABEL_SURFACE_PROPAGATES_TO_ALL_REAL_TIMES_AND_JOINT_SMOOTHNESS_WITHOUT_AN_INVARIANT_CUT_R3
open Set Filter Function Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput Tod4
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 0
variable {M S:Type*}[TopologicalSpace M][ChartedSpace SpaceTimeModel M][TopologicalSpace S][ChartedSpace SpaceModel S]
 [IsManifold STModel ∞ M][IsManifold CutModel ∞ S][T2Space M][SecondCountableTopology M][MeasurableSpace M][BorelSpace M]

/-- C30R §§5.1–5.3, before deciding whether some true intersection
origins are missing. The SAME complete angular action defined by the
unique signed maximal-ray recipients throughout the real finite edge is
a jointly smooth isometry of a single positive angular metric there.
The two different local mechanisms (cut on an ordinary sheet, equivariant
material origin on a double chart) meet in the original physical bilinear
form, not in an invented globally smooth cut immersion. -/
theorem the_original_degree_section_has_a_single_global_smooth_isometric_angular_action_on_its_entire_mixed_edge_with_the_true_signed_labels_and_the_equivariant_material_origin_on_its_genuine_open_region
    {H:ClassificationInput (M:=M) (S:=S)}(R:OriginalC30RSignedDegreeSection H):
    let E:=edgeOf R.sectionSet;let X:=H.originalPhysicalSeparatedDoubleSurface;let I:=𝓘(ℝ,RealAnglePlane)
    let cut:=fun x:E=>x.val.point
    ∃(P:ℝ→E→E)(k:E→Bool×(M×SpaceTimeModel))(U:Set E)(b:U→X),
      IsOpen U ∧ doubleEdgeOf R⊆U ∧ (∀s x,P s x∈U↔x∈U) ∧ NativeMixedLabelDynamics R P k U b ∧
      (∀x:U,∀n:X,H.OriginalSignedCutRayOrigin (k x.val).1 (k x.val).2 n.val↔n=b x) ∧
      (∀x:U,∀s,∀z:U,z.val=P s x.val→b z=H.originalDoubleKillingLabel s (b x)) ∧
      let orig:=fun z:E=>if hz:z∈U then (b ⟨z,hz⟩).val.point else cut z
      ∃(A:E→NativeMixedMetricRoom H E)(ch:ChartedSpace RealAnglePlane E),
      let _ :ChartedSpace RealAnglePlane E:=ch
      ∃γ:E→RealAnglePlane→L[ℝ]RealAnglePlane→L[ℝ]ℝ,IsManifold I ∞ E ∧
        (∀x v,v≠0→0<γ x v v) ∧ (∀x v w,γ x v w=γ x w v) ∧
        ContMDiff (RModel.prod I) I ∞ (fun a:ℝ×E=>P a.1 a.2) ∧
        (∀s,ContMDiff I I ∞ (P s) ∧ ∀x,∀v w:TangentSpace I x,
          γ (P s x) (mfderiv I I (P s) x v) (mfderiv I I (P s) x w)=γ x v w) ∧
          (∀p,chartAt RealAnglePlane p=(A p).chart) ∧
          (∀p,p∈doubleEdgeOf R→(A p).anchor=orig) ∧
          (∀p,p∉doubleEdgeOf R→(A p).anchor=cut) ∧
          (∀i p,p∈(A i).chart.source→∀v w:RealAnglePlane,γ p v w=(A i).gram ((A i).chart p)
            (mfderiv I I (A i).chart p v) (mfderiv I I (A i).chart p w)) ∧
          (∀i y,y∈(A i).chart.target→∀v w:RealAnglePlane,
            γ ((A i).chart.symm y) (mfderiv I I (A i).chart.symm y v) (mfderiv I I (A i).chart.symm y w)=(A i).gram y v w) ∧
          ∀(i:E)(y:RealAnglePlane), y∈(A i).chart.target→∀v w:RealAnglePlane,ContDiffAt ℝ ∞ (fun t:RealAnglePlane=>(A i).gram t v w) y:=by
  classical
  intro E X I cut
  obtain ⟨P,k,U,b,oU,real,invariant,owner,eq,dyn,A,ch,γ,man,chosen,_,corner,kind,pos,symm,price,back,smooth⟩:=
    the_actual_mixed_edge_of_the_original_degree_section_carries_one_smooth_positive_symmetric_angular_metric_with_its_genuine_physical_cut_and_origin_readings_in_all_native_coordinates R
  letI :ChartedSpace RealAnglePlane E:=ch
  letI :IsManifold I ∞ E:=man
  letI :CompactSpace E:=isCompact_iff_compactSpace.mp R.mixed.1
  let F:=fun a:ℝ×E=>P a.1 a.2
  have localIso(p:E):∀ᶠ a in 𝓝 ((0:ℝ),p),ContMDiffAt (RModel.prod I) I ∞ F a ∧ ∀v w:TangentSpace I a.2,
      γ (F a) (mfderiv I I (P a.1) a.2 v) (mfderiv I I (P a.1) a.2 w)=γ a.2 v w:=by
    have hit:p∈(A p).chart.source:=(chosen p) ▸ mem_chart_source RealAnglePlane p
    by_cases db:p∈doubleEdgeOf R
    · obtain ⟨physical,inside⟩:=(kind p).1 db
      exact at_every_material_corner_of_the_true_mixed_edge_the_original_physical_motion_is_locally_jointly_smooth_and_preserves_the_entire_glued_angular_metric R dyn eq (A p) p hit (chosen p).symm inside physical γ (price p)
    · obtain ⟨physical,sg,actual⟩:=(kind p).2 db
      exact in_an_ordinary_room_of_the_same_actual_mixed_finite_edge_the_stationary_label_action_is_jointly_smooth_and_isometric_for_its_actual_glued_angular_metric_on_a_whole_time_and_space_germ R dyn (A p) p hit (chosen p).symm physical sg actual γ (price p)
  obtain ⟨jp,isom⟩:=
    an_all_time_generator_label_action_with_the_true_local_smooth_isometric_germ_on_each_point_of_one_compact_surface_is_jointly_smooth_and_preserves_the_same_angular_metric_at_every_real_time γ P dyn.zero dyn.add localIso
  refine ⟨P,k,U,b,oU,real,invariant,dyn,owner,eq,?_⟩
  intro orig
  exact ⟨A,ch,γ,man,pos,symm,jp,isom,chosen,corner,fun p h=>((kind p).2 h).1,price,back,smooth⟩
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_original_degree_section_has_a_single_global_smooth_isometric_angular_action_on_its_entire_mixed_edge_with_the_true_signed_labels_and_the_equivariant_material_origin_on_its_genuine_open_region
