import TOD6_OTHER_END_ACTUAL_C30R_THE_ACTUAL_SEPARATED_ORIGIN_OF_A_SIGNED_PHASE_SURVIVES_EVERY_FINITE_CHANGE_OF_ITS_REAL_AFFINE_GENERATOR_READINGS_AND_BOTH_OUTGOING_AXES_AT_A_GENUINE_DOUBLE_LABEL_WITHOUT_ASSUMING_PATH_INDEPENDENCE_R6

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
theorem two_genuine_signed_phase_labels_with_the_same_physical_bifurcation_origin_join_by_two_ordinary_rereadings_and_one_real_corner_axis_switch_and_this_criterion_is_exact
    [T2Space M](H:ClassificationInput (M:=M) (S:=S))(u v:Bool×(M×SpaceTimeModel))
    (l m:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside))
    (hu:H.OriginalSignedCutRayOrigin u.1 u.2 l)(hv:H.OriginalSignedCutRayOrigin v.1 v.2 m):
    l=m↔Relation.ReflTransGen H.OriginalSignedGeneratorReadStep u v:=by
  constructor
  · intro eq;subst m
    obtain ⟨both,A,src⟩:=hu
    obtain ⟨_,B,dst⟩:=hv
    have ray:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
    have a:H.OriginalSignedGeneratorReadStep u (u.1,A.phase u.1):=.ordinary u.1 u.2 (A.phase u.1) (ray.symm src)
    have c:H.OriginalSignedGeneratorReadStep (u.1,A.phase u.1) (v.1,B.phase v.1):=.corner l both A B u.1 v.1
    have b:H.OriginalSignedGeneratorReadStep (v.1,B.phase v.1) v:=.ordinary v.1 (B.phase v.1) v.2 dst
    exact ((Relation.ReflTransGen.single a).tail c).tail b
  · intro walk
    have same:=(H.any_finite_walk_of_true_signed_generator_rereadings_and_actual_same_label_double_axis_switches_transports_the_initial_original_separated_origin_without_ambiguity_in_either_direction walk l).mp hu
    exact H.the_true_incidence_between_an_oriented_cut_phase_and_a_separated_bifurcation_origin_is_functional_preserved_on_its_whole_actual_ray_and_equivariant_for_every_original_stationary_time.1 _ _ _ _ same hv
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.two_genuine_signed_phase_labels_with_the_same_physical_bifurcation_origin_join_by_two_ordinary_rereadings_and_one_real_corner_axis_switch_and_this_criterion_is_exact
