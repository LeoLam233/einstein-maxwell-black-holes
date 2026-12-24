import TOD6_OTHER_END_ACTUAL_C30R_ORIGINAL_STATIONARY_TRANSLATION_OF_A_GENUINE_SEPARATED_CORNER_CARRIES_EACH_REGISTERED_OUTGOING_PHASE_TO_THE_SAME_TRUE_AFFINE_GENERATOR_IN_ANY_INDEPENDENTLY_CHOSEN_RECEIVING_FOOT_CHART_R8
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
def OriginalSignedCutRayOrigin (H:ClassificationInput (M:=M) (S:=S))(b:Bool)(z:M×SpaceTimeModel)
    (l:OriginalExteriorSideGerm (originalExteriorSideLabels H.outside)):Prop:=
  l.point∈H.HplusClosed∩H.HminusClosed ∧ ∃A:H.ActualDoubleAxisMark l,H.originalSameOrientedAffineGenerator (A.phase b) z
theorem the_true_incidence_between_an_oriented_cut_phase_and_a_separated_bifurcation_origin_is_functional_preserved_on_its_whole_actual_ray_and_equivariant_for_every_original_stationary_time
    [T2Space M](H:ClassificationInput (M:=M) (S:=S)):
    (∀b z l m,H.OriginalSignedCutRayOrigin b z l→H.OriginalSignedCutRayOrigin b z m→l=m) ∧
    (∀b z w l,H.OriginalSignedCutRayOrigin b z l→H.originalSameOrientedAffineGenerator z w→H.OriginalSignedCutRayOrigin b w l) ∧
    (∀s b z l,H.OriginalSignedCutRayOrigin b z l→H.OriginalSignedCutRayOrigin b (H.stationaryPhase s z) (H.actualSeparatedStationaryHomeomorph s l)):=by
  have eq:=H.original_same_oriented_affine_generator_is_an_equivalence_on_actual_physical_phases
  refine ⟨?_,?_,?_⟩
  · rintro b z l m ⟨lo,A,az⟩ ⟨mo,B,bz⟩
    exact A.equality_of_the_true_oriented_maximal_affine_generators_for_two_actual_same_sign_double_labels_forces_equality_of_the_separated_labels_not_merely_the_physical_origins B b lo mo (eq.trans az (eq.symm bz))
  · rintro b z w l ⟨lo,A,az⟩ rel
    exact ⟨lo,A,eq.trans az rel⟩
  · rintro s b z l ⟨lo,A,az⟩
    let m:=H.actualSeparatedStationaryHomeomorph s l
    have here:m.point∈H.HplusClosed∩H.HminusClosed:=⟨H.actual_Hplus_closed_stationary s lo.1,H.actual_Hminus_closed_stationary s lo.2⟩
    obtain ⟨B⟩:=H.both_genuine_normalized_axes_at_each_actual_separated_double_corner_own_their_original_positive_interior_side_and_canonical_physical_columns m here.1 here.2
    obtain ⟨_,same⟩:=A.the_true_stationary_translation_carries_one_axis_of_the_selected_origin_to_the_true_positive_ray_of_any_independent_mark_at_the_actual_transported_label l s b B
    have pass:=H.real_positive_initial_phase_scalings_and_the_true_stationary_differential_preserve_membership_in_the_same_original_oriented_maximal_affine_generator.2 _ _ s az
    exact ⟨here,B,eq.trans (eq.symm same) pass⟩
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.the_true_incidence_between_an_oriented_cut_phase_and_a_separated_bifurcation_origin_is_functional_preserved_on_its_whole_actual_ray_and_equivariant_for_every_original_stationary_time
