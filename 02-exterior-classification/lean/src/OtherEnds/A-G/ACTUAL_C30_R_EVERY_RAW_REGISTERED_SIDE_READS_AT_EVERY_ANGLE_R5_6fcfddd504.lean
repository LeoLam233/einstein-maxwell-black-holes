import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_PHYSICAL_DOUBLE_LABEL_OWNS_ONE_ORIGINAL_SIGNED_OUTGOING_AXIS_MARK_WITH_ITS_OPEN_DOC_GERM_GENUINE_TWO_FOOT_CURVES_AND_SAME_SIGNED_MAXIMAL_RAY_EXCLUSION_R4
import TOD6_OTHER_END_ACTUAL_EVERY_ACTUALLY_SELECTED_DOUBLE_HORIZON_LABEL_HAS_ONE_PERSISTENT_PHYSICAL_WINDOW_WITH_ITS_OWN_NATIVE_NULL_FOLIATION_BOX_AND_EXACT_BOTH_SHEET_GATE_R2
import TOD6_OTHER_END_ACTUAL_THE_SAME_SELECTED_CLOSED_DOUBLE_STRATUM_HAS_A_SPECIFIC_SMOOTH_ANGULAR_PROJECTION_AND_ACTUAL_SPACETIME_IMMERSION_READING_EVERY_GENUINE_LABEL
import TOD6_OTHER_END_ACTUAL_AT_ONE_SELECTED_ORIGINAL_SEPARATED_LABEL_ANY_TWO_REAL_OPEN_SIDE_REPRESENTATIVES_HAVE_IDENTICAL_CLOSURES_ON_A_SINGLE_UNRESTRICTED_SPACETIME_NEIGHBORHOOD_R2
import TOD6_OTHER_END_ACTUAL_RECIPROCAL_RELATIVE_SCREEN_GERMS_MAKE_AN_OPEN_HOMEOMORPHISM_IN_WHICH_EVERY_SOURCE_POINT_RETAINS_ITS_TRUE_PHYSICAL_BRANCH_READINGS
import TOD6_OTHER_END_ACTUAL_RESTRICTING_A_TRUE_LABEL_WINDOW_TO_THE_ACTUAL_PHYSICAL_SECTION_AND_FACE_LOCUS_KEEPS_THE_OPEN_RELATIVE_EDGE_PROJECTION_AND_ITS_SPECIFIC_INVERSE_R2
import TOD6_OTHER_END_ACTUAL_NESTED_OPEN_PHYSICAL_OR_SEPARATED_EDGE_PATCHES_COMPOSE_TO_ONE_OPEN_ANGULAR_CHART_WITH_THE_EXACT_COMPOSITE_READBACK_R6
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

namespace ClassificationInput.ActualDoubleAxisMark
theorem the_selected_corner_angle_is_a_homeomorphism_onto_a_relatively_open_neighborhood_of_the_entire_separated_double_stratum_not_only_an_injective_map_into_its_projected_physical_image
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (A:H.ActualDoubleAxisMark l)(double:l.point∈H.HplusClosed∩H.HminusClosed):
    let X:=OriginalCornerTransversePlane A.room.axis;let J:=A.room.actualAngularLipImmersion;let q:=A.room.actualDoubleAngle
    let Y:=OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    let Z:Set Y:=OriginalExteriorSideGerm.point ⁻¹' (H.HplusClosed∩H.HminusClosed)
    ∃(O:Set X)(C:Set Z),IsOpen O ∧ 0∈O ∧ IsOpen C ∧ (⟨l,double⟩:Z)∈C ∧
      ∃σ:O≃ₜC,(∀y:O,(σ y).val.val.point=J y.val ∧ (σ y).val.val.germ=𝓝[A.side] (J y.val) ∧ q ((σ y).val.val.point)=y.val) ∧
        ∀x:C,(σ.symm x).val=q x.val.val.point:=by
  intro X J q Y Z
  let π:Y→M:=OriginalExteriorSideGerm.point
  let K:=H.HplusClosed∩H.HminusClosed
  obtain ⟨_,_,W,B,wo,wp,_,_,_,bg,_,lo,lL,F,back,write⟩:=H.each_original_selected_double_label_owns_one_and_the_same_open_separated_window_with_its_true_closed_side_section_and_its_two_original_native_null_face_inequalities l double.1 double.2
  let L:Set Y:=OriginalExteriorSideGerm.sideWindow W B
  have same:=two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point l A.side B A.germ bg
  have sign:A.room.actualChosenSideGerm B:=by
    filter_upwards [same.1,A.sideRead] with x h w
    exact h.symm.trans w
  obtain ⟨j0,q0,jr,qr⟩:=A.room.the_true_common_lip_and_its_native_physical_angular_projection_are_smooth_reciprocal_readers_of_exactly_the_selected_double_stratum B sign
  have ft:Tendsto J (𝓝 (0:X)) (𝓝 l.point):=by
    have k:ContinuousAt J 0:=jr.self_of_nhds.1.continuousAt
    have zj:J 0=l.point:=j0
    have ew : 𝓝 (J (0:X)) = 𝓝 l.point := congrArg (fun q:M=>𝓝 q) zj
    exact le_trans k.tendsto ew.le
  let E:=K∩closure B
  have k0:J 0∈E:=⟨⟨jr.self_of_nhds.2.2.1,jr.self_of_nhds.2.2.2.1⟩,jr.self_of_nhds.2.1⟩
  have source:∀ᶠ y:X in 𝓝 0,ContinuousAt J y ∧ J y∈E ∧ q (J y)=y:=by
    filter_upwards [jr] with y h
    exact ⟨h.1.continuousAt,⟨⟨h.2.2.1,h.2.2.2.1⟩,h.2.1⟩,h.2.2.2.2⟩
  have target:∀ᶠ m in 𝓝 (J 0),∀hm:m∈E,ContinuousAt (fun u:E=>q u.val) (⟨m,hm⟩:E) ∧ J (q m)=m:=by
    rw [show J 0=l.point from j0]
    filter_upwards [qr] with m read
    intro hm
    have c:ContinuousAt q m:=read.1.continuousAt
    have inc:Continuous (fun v:E=>v.val):=continuous_subtype_val
    refine ⟨?_,read.2 hm.2 hm.1.1 hm.1.2⟩
    change ContinuousAt (q ∘ (fun v:E=>v.val)) (⟨m,hm⟩:E)
    exact ContinuousAt.comp (g:=q) (f:=fun v:E=>v.val) c inc.continuousAt
  have good:∀ᶠ y:X in 𝓝 0,𝓝[B] (J y)=𝓝[A.side] (J y) ∧ q (J y)=y:=by
    filter_upwards [ft.eventually (eventually_eventually_nhds.mpr same.1),jr] with y eq w
    exact ⟨(nhdsWithin_eq_iff_eventuallyEqSet.mpr (eventuallyEqSet_iff.mpr eq)).symm,w.2.2.2.2⟩
  obtain ⟨D,N,od,d0,opN,_,native,g,physical,_⟩:=reciprocal_screen_germs_with_relative_continuity_own_an_open_homeomorphism_whose_entire_source_also_retains_any_specified_original_label_property_valid_on_its_true_germ E (0:X) J q ((congrArg q j0).trans q0) k0 _ good source target
  let a:D:=⟨0,d0⟩
  have stamp:(g a).val.val=l.point:=(physical a).trans j0
  let P:Set E:=Subtype.val ⁻¹' W
  let R:Set Z:=Subtype.val ⁻¹' L
  obtain ⟨po,ro,h,hp,_⟩:=a_true_closed_side_label_window_restricts_to_reciprocal_open_neighborhoods_of_the_actual_physical_edge_and_its_original_separated_preimage_with_the_same_point_projection π (closure B) W K L wo lo F back
  have shared:(g a).val∈P:=by change (g a).val.val∈W;rw [stamp];exact wp
  have inj:InjOn π L:=by
    intro x hx y hy ed
    let xx:L:=⟨x,hx⟩;let yy:L:=⟨y,hy⟩
    have e:F.symm xx=F.symm yy:=Subtype.ext ((back xx).trans (ed.trans (back yy).symm))
    exact congrArg Subtype.val (F.symm.injective e)
  have ctr:(h ⟨(g a).val,shared⟩).val=(⟨l,double⟩:Z):=Subtype.ext (inj (h ⟨(g a).val,shared⟩).property lL ((hp _).trans stamp))
  obtain ⟨O,C,oo,zero,co,base,σ,plt⟩:=a_chart_of_an_actual_physical_subspace_composes_at_every_shared_point_with_the_true_separated_projection_window_to_give_an_open_chart_in_the_full_labelled_edge D N P R od opN po ro g h a shared
  rw [ctr] at base
  have read(y:O):(σ y).val.val.point=J y.val ∧ (σ y).val.val.germ=𝓝[A.side] (J y.val) ∧ q ((σ y).val.val.point)=y.val:=by
    obtain ⟨w,hw,coord,trace⟩:=plt y
    let n:P:=⟨(g w).val,hw⟩
    let s:R:=h n
    have inL:(σ y).val.val∈L:=by rw [trace];exact s.property
    let m:L:=⟨(σ y).val.val,inL⟩
    have ev:(σ y).val.val.point=J y.val:=by rw [trace];exact (hp n).trans ((physical w).trans (congrArg J coord))
    have mark:m.val.germ=𝓝[B] m.val.point:=by
      have ch:=write (F.symm m)
      rw [F.apply_symm_apply,back m] at ch
      exact ch.2
    have eqG:𝓝[B] (J y.val)=𝓝[A.side] (J y.val):=coord ▸ (native w.val w.property).1
    have ang:q (J y.val)=y.val:=coord ▸ (native w.val w.property).2
    exact ⟨ev,(show (σ y).val.val.germ=𝓝[B] ((σ y).val.val.point) from mark).trans ((congrArg (fun p:M=>𝓝[B] p) ev).trans eqG),(congrArg q ev).trans ang⟩
  refine ⟨O,C,oo,zero,co,base,σ,read,?_⟩
  intro x
  simpa only [σ.apply_symm_apply] using (read (σ.symm x)).2.2.symm
end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.the_selected_corner_angle_is_a_homeomorphism_onto_a_relatively_open_neighborhood_of_the_entire_separated_double_stratum_not_only_an_injective_map_into_its_projected_physical_image
