import C30RSeatEndsAngularPhysicalRoot
import C30RSeatEndsCornerTrace
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_MARKED_TERMINAL_FINITE_SECTION_LABEL_READS_NEARBY_MEMBERSHIP_IN_THE_WHOLE_SEPARATED_EDGE_EXACTLY_AS_ITS_OWN_PHYSICAL_SMOOTH_SECTION_INTERSECTED_WITH_THE_TWO_ORIGINAL_CLOSED_HORIZONS_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_FINITE_RHO_RETURNED_BY_THE_ACTUAL_S1_NATIVE_TERMINAL_CUT_PAYS_THE_INTRINSIC_ORDINARY_AND_DOUBLE_END_GEOMETRY_IN_THAT_SAME_PHYSICAL_COPY_R2
import TOD6_OTHER_END_ACTUAL_C30R_THE_GENUINE_LOCAL_ORIGIN_FROM_THE_TRUE_FINITE_SPACELIKE_EDGE_IS_A_HOMEOMORPHISM_ONTO_AN_OPEN_PATCH_OF_THE_SEPARATED_BIFURCATION_SURFACE_AND_IS_READ_BY_BOTH_PHYSICAL_MAXIMAL_RAYS
import TOD6_OTHER_END_ACTUAL_C30R_EACH_ACTUAL_SEPARATED_BIFURCATION_POINT_OWNS_ONE_BOTH_AXIS_PHYSICAL_NORMALIZATION_IN_THE_VERY_SAME_PERSISTENT_LABEL_WINDOW_FOR_THAT_EXTERIOR_SIDE
import TOD6_OTHER_END_ACTUAL_C30R_THE_PERSISTENT_ORIGINAL_SELECTED_SIDE_LIFTS_A_TRUE_PHYSICAL_EDGE_HOMEOMORPHISM_AND_ALL_OF_ITS_INTRINSIC_POINTWISE_GENERATOR_INCIDENCE_WITH_THE_EXACT_PAIRED_ORIGIN
import TOD6_OTHER_END_ACTUAL_C30R_A_TRUE_LOCAL_EDGE_CHART_WITH_ANY_PHYSICAL_GENERATOR_ORIGIN_RELATION_TRANSFERS_TO_THE_ACTUAL_DISTINGUISHED_SEPARATED_FINITE_FACE_FROM_ITS_REAL_SET_GERM_AT_THE_BASE_LABEL
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_FINITE_FACE_OF_THE_SECTION_SMOOTHED_IN_ITS_OWN_ARBITRARY_REAL_TEMPORAL_CHART_SUPPLIES_THE_TWO_NATIVE_CORNER_CUT_JETS_AND_GRAPH_GERM
import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_KILLING_GROUP_ACTS_JOINTLY_CONTINUOUSLY_FOR_ALL_TIME_ON_THE_WHOLE_TRUE_SEPARATED_BIFURCATION_SURFACE_WITH_ITS_OWN_POINT_PROJECTION_AND_BOTH_CLOSED_HORIZON_LABELS
open Set Filter Function Metric Topology
open scoped Topology Manifold ContDiff
namespace EMClassification.C30RSeatEnds
open EMClassification EMClassification.ClassificationInput Tod4
noncomputable section
variable {M S : Type*} [TopologicalSpace M] [ChartedSpace SpaceTimeModel M]
  [TopologicalSpace S] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]
  [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
/-- Both actual outgoing maximal affine generators, and the selected physical origin,
read in one original local separated-corner homeomorphism. -/
def SamePhysicalCornerOrigin {H:ClassificationInput (M:=M) (S:=S)} (Γ:Set (ActualS1OriginalLabel H))
    (l:ActualS1OriginalLabel H) : Prop :=
    let Z:Set (ActualS1OriginalLabel H):=OriginalExteriorSideGerm.point ⁻¹' (H.HplusClosed ∩ H.HminusClosed)
    ∃A:H.ActualDoubleAxisMark l,let D:=A.room;let X:=OriginalCornerTransversePlane D.axis; let I:=𝓘(ℝ,X×ℝ)
      ∃(G:D.ActualPhysicalFootChart true A.side)(N:D.ActualPhysicalFootChart false A.side)(U:Set Γ)(V:Set Z),
        IsOpen U ∧ IsOpen V ∧ ∃j:U≃ₜV,(∃u:U,u.val.val=l ∧ (j u).val.val=l) ∧
        ∀u:U,let q:=u.val.val.point;let o:=(j u).val.val
          (q∈H.HplusClosed→H.OriginalSignedCutRayOrigin true (q,mfderiv I STModel G.flow (G.read q) ((0:X),1)) o ∧ D.actualDoubleAngle o.point=(G.read q).1) ∧
          (q∈H.HminusClosed→H.OriginalSignedCutRayOrigin false (q,mfderiv I STModel N.flow (N.read q) ((0:X),1)) o ∧ D.actualDoubleAngle o.point=(N.read q).1) ∧
          (q∈H.HplusClosed∩H.HminusClosed→ o.point=q ∧ o.germ=𝓝[A.side] q)

theorem the_actual_R20_double_label_has_its_original_two_maximal_generator_origins
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (mark:edgeOf R.sectionSet)(db:mark.val.point∈H.HplusClosed∩H.HminusClosed):
    SamePhysicalCornerOrigin (edgeOf R.sectionSet) mark.val := by
  classical
  let Γ:=edgeOf R.sectionSet
  let l:=mark.val
  let p:=l.point
  let Z:Set (ActualS1OriginalLabel H):=OriginalExteriorSideGerm.point ⁻¹' (H.HplusClosed∩H.HminusClosed)
  obtain ⟨_,_,_,raw⟩:=R.mixed
  obtain ⟨t,y,nat,V₀,U₀,_,_,g₀,o₀,p₀,_,old,_⟩:=raw mark
  let K:Set M:={w|∃v:SpaceModel,(nat.height v,v)∈nat.F.source ∧ nat.F (nat.height v,v)=(extChartAt STModel nat.m) w}
  have actual:=H.other_end_actual_the_original_finite_section_edge_germ_equals_the_own_smooth_physical_trace_on_the_two_closed_horizons_at_each_real_marked_label
    R.sectionSet R.closed R.connected R.nonempty l mark.property.1 mark.property.2 t y nat V₀ U₀ g₀ o₀ p₀ old
  obtain ⟨A,W,wo,wp,lo,ll,Win,read,_⟩:=H.the_registered_original_double_axis_mark_and_the_open_separated_side_window_can_always_be_chosen_to_use_the_identical_original_physical_room_and_DOC_representative l db.1 db.2
  refine ⟨A,?_⟩
  intro D X I
  obtain ⟨θ,rz,sm,up,down,_,real⟩:=D.the_original_ambient_spacelike_defining_function_produced_in_any_S1_temporal_room_can_be_read_in_the_selected_corner_chart_and_normalized_on_its_two_actual_null_axes A.orientation K nat.rho nat.rho_smooth nat.rho_zero nat.zero_germ nat.tangent_positive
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

/-- Exact partial smooth-sheet group read on an actual corner room. The
local Killing action is continuous, with its real identity, inverse and
composition laws. The two signed origin incidences are retained. -/
def SamePhysicalCornerAction {H:ClassificationInput (M:=M) (S:=S)} (Γ:Set (ActualS1OriginalLabel H))
    (l:ActualS1OriginalLabel H) : Prop :=
    ∃A:H.ActualDoubleAxisMark l,let D:=A.room;let X:=OriginalCornerTransversePlane D.axis;let I:=𝓘(ℝ,X×ℝ)
      ∃(G:D.ActualPhysicalFootChart true A.side)(N:D.ActualPhysicalFootChart false A.side)(U:Set Γ)(V:Set H.originalPhysicalSeparatedDoubleSurface),
      IsOpen U ∧ IsOpen V ∧ ∃j:U≃ₜV,(∃u:U,u.val.val=l ∧ (j u).val.val=l) ∧
      let face:=fun b:Bool=>if b then H.HplusClosed else H.HminusClosed
      let k:=fun (b:Bool)(q:M)=>(q,if b then mfderiv I STModel G.flow (G.read q) ((0:X),1) else mfderiv I STModel N.flow (N.read q) ((0:X),1))
      let Ω:Set (ℝ×U):={w|H.originalDoubleKillingLabel w.1 (j w.2).val∈V}
      IsOpen Ω ∧ (∀u:U,((0:ℝ),u)∈Ω) ∧ ∃P:Ω→U,Continuous P ∧
        (∀w:Ω,(j (P w)).val=H.originalDoubleKillingLabel w.val.1 (j w.val.2).val) ∧
        (∀w:Ω,w.val.1=0→P w=w.val.2) ∧
        (∀w:Ω,∃r:Ω,r.val=(-w.val.1,P w) ∧ P r=w.val.2) ∧
        (∀v w:Ω,w.val.2=P v→∃r:Ω,r.val=(w.val.1+v.val.1,v.val.2) ∧ P r=P w) ∧
        ∀w:Ω,let s:=w.val.1;let a:=w.val.2;let z:=P w;let q₀:=a.val.val.point;let q₁:=z.val.val.point
          D.actualDoubleAngle (j z).val.val.point=D.actualDoubleAngle (H.flow.eval s (j a).val.val.point) ∧
          ∀i o:Bool,q₀∈face i→q₁∈face o→
            H.OriginalSignedCutRayOrigin i (k i q₀) (j a).val.val ∧
            H.OriginalSignedCutRayOrigin o (k o q₁) (H.actualSeparatedStationaryHomeomorph s (j a).val.val) ∧
            (i=o→H.originalSameOrientedAffineGenerator (H.stationaryPhase s (k i q₀)) (k o q₁))

theorem actual_R20_corner_label_has_original_stationary_action_and_both_affine_origins
    {H:ClassificationInput (M:=M) (S:=S)} (R:OriginalC30RSignedDegreeSection H)
    (l:edgeOf R.sectionSet)(db:l.val.point∈H.HplusClosed∩H.HminusClosed):
    SamePhysicalCornerAction (edgeOf R.sectionSet) l.val := by
  classical
  obtain ⟨A,G,N,U,V,uo,vo,j,mark,read⟩:=the_actual_R20_double_label_has_its_original_two_maximal_generator_origins R l db
  refine ⟨A,G,N,U,V,uo,vo,j,mark,?_⟩
  intro face k Ω
  obtain ⟨joint,Z₀,group,phys⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  let J:=fun z:ℝ×U=>H.originalDoubleKillingLabel z.1 (j z.2).val
  have jc:Continuous J:=joint.comp (continuous_fst.prodMk (continuous_subtype_val.comp (j.continuous.comp continuous_snd)))
  let T:Ω→V:=fun z=>⟨J z.val,z.property⟩
  let P:=fun z:Ω=>j.symm (T z)
  have Pcont:Continuous P:=j.symm.continuous.comp ((jc.comp continuous_subtype_val).subtype_mk _)
  have law(z:Ω):(j (P z)).val=H.originalDoubleKillingLabel z.val.1 (j z.val.2).val:=congrArg Subtype.val (j.apply_symm_apply (T z))
  have cancel{a b:U}(eq:(j a).val=(j b).val):a=b:=j.injective (Subtype.ext eq)
  have real(u:U)(i:Bool)(incl:u.val.val.point∈face i):H.OriginalSignedCutRayOrigin i (k i u.val.val.point) (j u).val.val:=by
    cases i with
    | false => exact ((read u).2.1 incl).1
    | true => exact ((read u).1 incl).1
  have transfer(s:ℝ)(i:Bool)(z v:M×SpaceTimeModel)(o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
      (start:H.OriginalSignedCutRayOrigin i z o)(last:H.OriginalSignedCutRayOrigin i v (H.actualSeparatedStationaryHomeomorph s o)):
      H.originalSameOrientedAffineGenerator (H.stationaryPhase s z) v:=by
    obtain ⟨_,L,phase⟩:=start
    obtain ⟨_,R,target⟩:=last
    have mid:=(L.the_true_stationary_translation_carries_one_axis_of_the_selected_origin_to_the_true_positive_ray_of_any_independent_mark_at_the_actual_transported_label o s i R).2
    have first:=H.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator.2 _ _ s phase
    have eq:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
    exact eq.trans (eq.symm first) (eq.trans mid target)
  refine ⟨vo.preimage jc,fun u=>?_,P,Pcont,law,?_,?_,?_,?_⟩
  · change H.originalDoubleKillingLabel 0 (j u).val∈V
    rw [Z₀];exact (j u).property
  · intro w t0
    apply cancel
    rw [law,t0,Z₀]
  · intro w
    have inv:H.originalDoubleKillingLabel (-w.val.1) (j (P w)).val=(j w.val.2).val:=by
      rw [law,←group,neg_add_cancel,Z₀]
    let r:Ω:=⟨(-w.val.1,P w),by change H.originalDoubleKillingLabel (-w.val.1) (j (P w)).val∈V;rw [inv];exact (j w.val.2).property⟩
    exact ⟨r,rfl,cancel ((law r).trans inv)⟩
  · intro v w eq
    have add:H.originalDoubleKillingLabel (w.val.1+v.val.1) (j v.val.2).val=(j (P w)).val:=by
      rw [group,←law v,←eq,←law w]
    let r:Ω:=⟨(w.val.1+v.val.1,v.val.2),by change H.originalDoubleKillingLabel (w.val.1+v.val.1) (j v.val.2).val∈V;rw [add];exact (j (P w)).property⟩
    exact ⟨r,rfl,cancel ((law r).trans add)⟩
  · intro w s a z q₀ q₁
    have origin:(j z).val.val=H.actualSeparatedStationaryHomeomorph s (j a).val.val:=congrArg Subtype.val (law w)
    have image:(j z).val.val.point=H.flow.eval s (j a).val.val.point:=(congrArg (fun r:H.originalPhysicalSeparatedDoubleSurface=>r.val.point) (law w)).trans (phys s _)
    refine ⟨congrArg A.room.actualDoubleAngle image,?_⟩
    intro i o hi ho
    have rs:=real a i hi
    have rt:H.OriginalSignedCutRayOrigin o (k o q₁) (H.actualSeparatedStationaryHomeomorph s (j a).val.val):=by rw [←origin];exact real z o ho
    refine ⟨rs,rt,?_⟩
    rintro rfl
    exact transfer s i (k i q₀) (k i q₁) (j a).val.val rs rt

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.actual_R20_corner_label_has_original_stationary_action_and_both_affine_origins
