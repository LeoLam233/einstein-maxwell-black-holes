import TOD6_OTHER_END_ACTUAL_C30R_EVERY_TRUE_PHYSICAL_DOUBLE_LABEL_OWNS_ONE_ORIGINAL_SIGNED_OUTGOING_AXIS_MARK_WITH_ITS_OPEN_DOC_GERM_GENUINE_TWO_FOOT_CURVES_AND_SAME_SIGNED_MAXIMAL_RAY_EXCLUSION_R4
import TOD6_OTHER_END_ACTUAL_EVERY_ACTUALLY_SELECTED_DOUBLE_HORIZON_LABEL_HAS_ONE_PERSISTENT_PHYSICAL_WINDOW_WITH_ITS_OWN_NATIVE_NULL_FOLIATION_BOX_AND_EXACT_BOTH_SHEET_GATE_R2
import TOD6_OTHER_END_ACTUAL_EVERY_POINT_OF_THE_TRUE_COMMON_ANGULAR_LIP_IS_AN_ACTUAL_DOUBLE_HORIZON_EVENT_IN_THE_CLOSURE_OF_THIS_SPECIFIC_SELECTED_OPEN_SIDE_AND_THE_NATIVE_ANGULAR_READER_IS_ITS_LEFT_INVERSE_R4
import TOD6_OTHER_END_ACTUAL_THE_ACTUAL_ORIGINAL_SPATIAL_CORNER_SURFACE_HAS_A_SINGLE_INTRINSIC_SMOOTH_PHYSICAL_METRIC_ON_THE_REAL_TWO_DIMENSIONAL_LIP_IN_ITS_OWN_NATIVE_LABELS_R2
import TOD6_OTHER_END_ACTUAL_THE_FULL_REAL_FOOT_READER_OF_EITHER_CHOSEN_HORIZON_RETURNS_THE_NATIVE_ANGLE_AND_EXACT_ZERO_ON_ITS_ACTUAL_COMMON_LIP
import TOD6_OTHER_END_ACTUAL_AT_ONE_SELECTED_ORIGINAL_SEPARATED_LABEL_ANY_TWO_REAL_OPEN_SIDE_REPRESENTATIVES_HAVE_IDENTICAL_CLOSURES_ON_A_SINGLE_UNRESTRICTED_SPACETIME_NEIGHBORHOOD_R2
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
theorem each_actual_registered_corner_lip_owns_one_continuous_injective_separated_writer_from_an_open_angle_disk_with_its_exact_physical_origin_and_selected_DOC_germ_at_every_true_angle
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}(l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (A:H.ActualDoubleAxisMark l)(double:l.point∈H.HplusClosed∩H.HminusClosed):
    let X:=OriginalCornerTransversePlane A.room.axis;let J:=A.room.actualAngularLipImmersion
    let Z:=OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
    ∃O:Set X,IsOpen O ∧ ∃z:O,z.val=0 ∧ ∃σ:O→Z,Continuous σ ∧ Injective σ ∧ σ z=l ∧
      ∀x:O,(σ x).point=J x.val ∧ (σ x).germ=𝓝[A.side] (J x.val) ∧ J x.val∈H.HplusClosed∩H.HminusClosed:=by
  intro X J Z
  let B:=A.foot true
  have z0:J 0=l.point:=(B.lip.self_of_nhds).symm.trans B.flow_zero
  obtain ⟨_,_,W,P,wo,wp,_,_,_,pg,_,_,ll,F,back,write⟩:=H.each_original_selected_double_label_owns_one_and_the_same_open_separated_window_with_its_true_closed_side_section_and_its_two_original_native_null_face_inequalities l double.1 double.2
  have same:=two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point l A.side P A.germ pg
  have sm:=A.room.the_physical_native_lip_map_and_its_own_actual_metric_are_jointly_smooth_in_one_original_label_germ.1
  have jt:Tendsto J (𝓝 (0:X)) (𝓝 l.point):=by
    have dd:ContinuousAt J 0:=sm.self_of_nhds.continuousAt
    simpa only [z0] using dd.tendsto
  have hit:=A.room.each_point_of_its_real_common_lip_belongs_to_the_closure_of_the_same_selected_side_and_to_both_original_horizons_and_its_native_angle_reads_back_exactly A.side A.sideRead
  have nr:∀ᶠ y:X in 𝓝 0,ContinuousAt J y ∧ J y∈closure P∩W ∧ 𝓝[P] (J y)=𝓝[A.side] (J y) ∧ J y∈H.HplusClosed∩H.HminusClosed ∧ B.read (J y)=(y,0):=by
    filter_upwards [sm,hit,B.the_angular_foot_reader_on_its_own_common_lip_returns_the_actual_original_angle_and_exact_zero_clock,jt.eventually (wo.mem_nhds wp),jt.eventually same.2,jt.eventually (eventually_eventually_nhds.mpr same.1)] with y cy hy read openW cls eq
    exact ⟨cy.continuousAt,⟨cls.mp hy.1,openW⟩,(nhdsWithin_eq_iff_eventuallyEqSet.mpr (eventuallyEqSet_iff.mpr eq)).symm,⟨hy.2.1,hy.2.2.1⟩,read⟩
  obtain ⟨O,each,op,oz⟩:=_root_.mem_nhds_iff.mp nr
  let z:O:=⟨0,oz⟩
  let j:O→(closure P∩W:Set M):=fun y=>⟨J y.val,(each y.property).2.1⟩
  let σ:O→Z:=fun y=>(F (j y)).val
  have jc:Continuous j:=by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn J O from fun y hy=>(each hy).1.continuousWithinAt)
  have sc:Continuous σ:=continuous_subtype_val.comp (F.continuous.comp jc)
  have eq(y:O):(σ y).point=J y.val:= (write (j y)).1
  have sz:F (j z)=⟨l,ll⟩:=by
    apply F.symm.injective
    apply Subtype.ext
    rw [F.symm_apply_apply]
    exact z0.trans (back ⟨l,ll⟩).symm
  refine ⟨O,op,z,rfl,σ,sc,?_,congrArg (fun x=>x.val) sz,?_⟩
  · intro y u h
    apply Subtype.ext
    have e:J y.val=J u.val:=(eq y).symm.trans ((congrArg OriginalExteriorSideGerm.point h).trans (eq u))
    have v:=((each y.property).2.2.2.2).symm.trans ((congrArg B.read e).trans (each u.property).2.2.2.2)
    exact congrArg Prod.fst v
  · intro y
    exact ⟨eq y,(write (j y)).2.trans (each y.property).2.2.1,(each y.property).2.2.2.1⟩
end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.each_actual_registered_corner_lip_owns_one_continuous_injective_separated_writer_from_an_open_angle_disk_with_its_exact_physical_origin_and_selected_DOC_germ_at_every_true_angle
