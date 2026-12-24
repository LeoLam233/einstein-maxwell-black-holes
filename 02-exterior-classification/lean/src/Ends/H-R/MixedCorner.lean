import C30RSeatEndsActualCornerAction
import TOD6_OTHER_END_ACTUAL_C30R_EVERY_GENUINE_MIXED_FINITE_EDGE_HAS_A_SINGLE_SELECTION_OF_SIGNED_PHYSICAL_GENERATOR_MARKS_WITHOUT_CHOOSING_COORDINATES_OR_REQUIRING_A_GLOBAL_OBSERVER_R3

import TOD6_OTHER_END_ACTUAL_C30R_ANY_REGISTERED_DOUBLE_ROOM_OWNS_THE_GERM_AND_PHYSICAL_CLOSED_SIDE_OF_EVERY_NEARBY_SEPARATED_LABEL_SO_ITS_RETURN_ORIGIN_AT_A_DOUBLE_EVENT_IS_THE_LABEL_ITSELF

import TOD6_OTHER_END_ACTUAL_C30R_ANY_RECEIVING_FOOT_CHART_OF_A_TRUE_REGISTERED_CORNER_PAYS_ITS_POSITIVE_HEIGHT_AND_CANONICAL_ORDINARY_PHASE_ON_THE_SAME_PHYSICAL_FACE

import TOD6_OTHER_END_ACTUAL_C30R_THE_TRUE_DISTINGUISHED_SEPARATED_FINITE_EDGE_OF_THE_REAL_SMOOTHED_SPACELIKE_SECTION_HAS_ITS_INTRINSIC_BIFURCATION_ORIGIN_HOMEOMORPHISM_AND_BOTH_ORIGINAL_PHYSICAL_MAXIMAL_RAY_IDENTITIES

import TOD6_OTHER_END_ACTUAL_C30R_ON_SIGNED_MAXIMAL_PHASES_WITH_A_GENUINE_BIFURCATION_ORIGIN_EQUALITY_OF_THE_SEPARATED_ORIGIN_IS_EQUIVALENT_TO_A_REAL_FINITE_TWO_FACE_WALK_OF_AT_MOST_THREE_ORIGINAL_AXIS_READINGS_R6

import TOD6_OTHER_END_ACTUAL_C30R_THE_ORIGINAL_KILLING_GROUP_ACTS_JOINTLY_CONTINUOUSLY_FOR_ALL_TIME_ON_THE_WHOLE_TRUE_SEPARATED_BIFURCATION_SURFACE_WITH_ITS_OWN_POINT_PROJECTION_AND_BOTH_CLOSED_HORIZON_LABELS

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

theorem the_actual_R20_corner_chart_transports_its_intrinsic_marks_under_the_original_stationary_flow
    [T2Space M][SecondCountableTopology M]
    (H:ClassificationInput (M:=M) (S:=S)) (S₁:OriginalC30RSignedDegreeSection H)
    (edge:∀x∈C30RSeatEnds.edgeOf S₁.sectionSet,x.point∈H.HplusClosed∪H.HminusClosed)
    (k:C30RSeatEnds.edgeOf S₁.sectionSet→Bool×(M×SpaceTimeModel))(mk:H.IntrinsicMixedFiniteSectionMark (C30RSeatEnds.edgeOf S₁.sectionSet) k)
    (u:C30RSeatEnds.edgeOf S₁.sectionSet)(db:u.val.point∈H.HplusClosed∩H.HminusClosed):
    let C:=C30RSeatEnds.edgeOf S₁.sectionSet;let l:=u.val
    ∃(U:Set C)(V:Set H.originalPhysicalSeparatedDoubleSurface),IsOpen U ∧ IsOpen V ∧
      ∃(j:U≃ₜV)(u₀:U),u₀.val.val=l ∧ (j u₀).val.val=l ∧
       ∃T:Set U,IsOpen T ∧ u₀∈T ∧ (∀u∈T,H.OriginalSignedCutRayOrigin (k u.val).1 (k u.val).2 (j u).val.val) ∧
       let Ω:Set (ℝ×U):={a|H.originalDoubleKillingLabel a.1 (j a.2).val∈V}
       IsOpen Ω ∧ (∀u:U,((0:ℝ),u)∈Ω) ∧ ∃P:Ω→U,Continuous P ∧
        (∀z:Ω,(j (P z)).val=H.originalDoubleKillingLabel z.val.1 (j z.val.2).val) ∧ (∀z:Ω,z.val.1=0→P z=z.val.2) ∧
        ∀z:Ω,z.val.2∈T→P z∈T→Relation.ReflTransGen H.OriginalSignedGeneratorReadStep
          ((k z.val.2.val).1,H.stationaryPhase z.val.1 (k z.val.2.val).2) (k (P z).val):=by
  classical
  intro C l
  let p:=l.point
  obtain ⟨A,G,N,U,V,ou,ov,j,⟨u₀,base,origin⟩,read⟩:=C30RSeatEnds.the_actual_R20_double_label_has_its_original_two_maximal_generator_origins S₁ u db
  let π:=fun a:U=>a.val.val.point
  have anchors:Tendsto (fun a:U=>a.val.val) (𝓝 u₀) (𝓝 l):=by
    have h:Tendsto (fun a:U=>a.val.val) (𝓝 u₀) (𝓝 u₀.val.val):=(continuous_subtype_val.comp continuous_subtype_val).tendsto u₀
    simpa only [base] using h
  have events:Tendsto π (𝓝 u₀) (𝓝 p):=OriginalExteriorSideGerm.point_continuous.continuousAt.tendsto.comp anchors
  have upper:=A.in_any_receiving_foot_chart_of_the_true_selected_corner_the_reading_of_a_nondouble_cut_point_is_strictly_positive_and_its_actual_column_is_the_true_ordinary_mark_of_the_same_ray true G
  have lower:=A.in_any_receiving_foot_chart_of_the_true_selected_corner_the_reading_of_a_nondouble_cut_point_is_strictly_positive_and_its_actual_column_is_the_true_ordinary_mark_of_the_same_ray false N
  have real:=A.the_physical_side_of_any_registered_double_room_gives_every_nearby_actual_separated_label_its_own_germ_and_identifies_any_same_event_origin_with_that_label db
  have ray:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
  let belongs:=fun v:U=>H.OriginalSignedCutRayOrigin (k v.val).1 (k v.val).2 (j v).val.val
  have hit:∀ᶠ v in 𝓝 u₀,belongs v:=by
    filter_upwards [anchors.eventually real,events.eventually upper,events.eventually lower] with v localSide up dn
    let a:=v.val.val;let t:=a.point;let o:=(j v).val.val
    have x:=mk v.val
    by_cases both:t∈H.HplusClosed∩H.HminusClosed
    · have st:(k v.val).1=true:=x.2.1.mpr both.1
      have info:=(read v).2.2 both
      have self:o=a:=localSide.2.2 _ info.1 info.2
      obtain ⟨R,kR⟩:=x.2.2.1 both
      change H.OriginalSignedCutRayOrigin (k v.val).1 (k v.val).2 o
      rw [self,st,kR];exact ⟨both,R,ray.refl _⟩
    · have choose:=x.2.2.2 both
      change H.OriginalSignedCutRayOrigin (k v.val).1 (k v.val).2 o
      cases b:(k v.val).1
      · rw [b] at choose
        have notup:t∉H.HplusClosed:=fun h=>Bool.noConfusion (b.symm.trans (x.2.1.mpr h))
        have lo:t∈H.HminusClosed:=(edge a v.val.property).resolve_left notup
        obtain ⟨ib,R,same⟩:=((read v).2.1 lo).1
        have good:=((dn localSide.1 lo both).2.2 o R same).1
        exact ⟨ib,R,ray.trans same (choose.2.2 _ good).2⟩
      · rw [b] at choose
        have hi:t∈H.HplusClosed:=x.2.1.mp b
        obtain ⟨ib,R,same⟩:=((read v).1 hi).1
        have good:=((up localSide.1 hi both).2.2 o R same).1
        exact ⟨ib,R,ray.trans same (choose.2.2 _ good).2⟩
  obtain ⟨T,all,ot,tu⟩:=_root_.mem_nhds_iff.mp hit
  refine ⟨U,V,ou,ov,j,u₀,base,origin,T,ot,tu,fun u hu=>all hu,?_⟩
  intro Ω
  obtain ⟨joint,Z₀,_,_⟩:=H.the_actual_Killing_action_on_the_original_separated_bifurcation_surface_itself_is_jointly_continuous_has_the_exact_group_law_and_projects_to_the_same_original_spacetime_flow
  let S:=fun w:ℝ×U=>H.originalDoubleKillingLabel w.1 (j w.2).val
  have sc:Continuous S:=joint.comp (continuous_fst.prodMk (continuous_subtype_val.comp (j.continuous.comp continuous_snd)))
  let landing:=fun w:Ω=>(⟨S w.val,w.property⟩:V)
  let P:=fun w:Ω=>j.symm (landing w)
  have law(w:Ω):(j (P w)).val=H.originalDoubleKillingLabel w.val.1 (j w.val.2).val:=congrArg Subtype.val (j.apply_symm_apply (landing w))
  refine ⟨ov.preimage sc,?_,P,j.symm.continuous.comp ((sc.comp continuous_subtype_val).subtype_mk _),law,?_,?_⟩
  · intro u;change H.originalDoubleKillingLabel 0 (j u).val∈V;rw [Z₀];exact (j u).property
  · intro z tz
    apply j.injective;apply Subtype.ext;rw [law,tz,Z₀]
  · intro z pre post
    have ready:=all pre
    have last:=all post
    have lifted:=(H.the_true_incidence_between_an_oriented_cut_phase_and_a_separated_bifurcation_origin_is_functional_preserved_on_its_whole_actual_ray_and_equivariant_for_every_original_stationary_time).2.2 z.val.1 (k z.val.2.val).1 (k z.val.2.val).2 (j z.val.2).val.val ready
    have eq:(j (P z)).val.val=H.actualSeparatedStationaryHomeomorph z.val.1 (j z.val.2).val.val:=congrArg Subtype.val (law z)
    exact (H.two_genuine_signed_phase_labels_with_the_same_physical_bifurcation_origin_join_by_two_ordinary_rereadings_and_one_real_corner_axis_switch_and_this_criterion_is_exact _ _ _ _ lifted last).mp eq.symm

end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_actual_R20_corner_chart_transports_its_intrinsic_marks_under_the_original_stationary_flow
