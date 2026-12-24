import TOD6_OTHER_END_ACTUAL_C30R_EACH_ACTUAL_SEPARATED_BIFURCATION_POINT_OWNS_ONE_BOTH_AXIS_PHYSICAL_NORMALIZATION_IN_THE_VERY_SAME_PERSISTENT_LABEL_WINDOW_FOR_THAT_EXTERIOR_SIDE

import TOD6_OTHER_END_ACTUAL_C30R_AROUND_EACH_REGISTERED_REAL_BIFURCATION_LABEL_ITS_ENTIRE_TRUE_ANGULAR_LIP_HAS_A_CONTINUOUS_INJECTIVE_SEPARATED_LIFT_WITH_ITS_OWN_POINT_AND_THE_SAME_CHOSEN_DOC_GERM_AT_EVERY_ANGLE_R2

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

theorem the_physical_side_of_any_registered_double_room_gives_every_nearby_actual_separated_label_its_own_germ_and_identifies_any_same_event_origin_with_that_label
    [MeasurableSpace M][BorelSpace M]{H:ClassificationInput (M:=M) (S:=S)}
    {l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)}
    (A:H.ActualDoubleAxisMark l)(double:l.point∈H.HplusClosed∩H.HminusClosed):
    ∀ᶠ x in 𝓝 l,x.point∈closure A.side ∧ x.germ=𝓝[A.side] x.point ∧
      ∀o:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside),o.point=x.point→ o.germ=𝓝[A.side] x.point→ o=x:=by
  let Z:=OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)
  let π:Z→M:=OriginalExteriorSideGerm.point
  have pc:Continuous π:=OriginalExteriorSideGerm.point_continuous
  obtain ⟨B,W,_,_,lo,ll,F,back,make⟩:=H.the_registered_original_double_axis_mark_and_the_open_separated_side_window_can_always_be_chosen_to_use_the_identical_original_physical_room_and_DOC_representative l double.1 double.2
  let L:Set Z:=OriginalExteriorSideGerm.sideWindow W B.side
  have same:=two_representatives_of_one_true_separated_original_exterior_label_agree_as_open_sides_and_as_closed_sides_near_its_physical_base_point l A.side B.side A.germ B.germ
  have pt:Tendsto π (𝓝 l) (𝓝 l.point):=pc.continuousAt.tendsto
  filter_upwards [show L∈𝓝 l from lo.mem_nhds ll,pt.eventually same.2,pt.eventually (eventually_eventually_nhds.mpr same.1)] with x inside cl near
  let u:L:=⟨x,inside⟩;let v:=F.symm u
  have px:v.val=x.point:=back u
  have wx:(F v).val=x:=congrArg Subtype.val (F.apply_symm_apply u)
  have hb:x.point∈closure B.side:=px ▸ v.property.1
  have gx:x.germ=𝓝[B.side] x.point:=by
    have rd:=(make v).2
    rw [wx,px] at rd;exact rd
  have gn:𝓝[A.side] x.point=𝓝[B.side] x.point:=nhdsWithin_eq_iff_eventuallyEqSet.mpr (eventuallyEqSet_iff.mpr near)
  have real:x.germ=𝓝[A.side] x.point:=gx.trans gn.symm
  refine ⟨cl.mpr hb,real,?_⟩
  intro o point' germ'
  have equ:o.germ=x.germ:=germ'.trans real.symm
  rcases x with ⟨xp,xg,xok⟩;rcases o with ⟨op,og,ook⟩
  change op=xp at point';change og=xg at equ
  subst op;subst og;rfl

end ClassificationInput.ActualDoubleAxisMark
end
end EMClassification
#print axioms EMClassification.ClassificationInput.ActualDoubleAxisMark.the_physical_side_of_any_registered_double_room_gives_every_nearby_actual_separated_label_its_own_germ_and_identifies_any_same_event_origin_with_that_label
