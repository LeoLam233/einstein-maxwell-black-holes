import DOC_ACTUAL_SIMPLY_CONNECTED_R2
import DOC_ACTUAL_ORIGINAL_ORBIT_TOPOLOGY_R2
import TOD2_FORWARD_KN_ACTUAL_THE_TWIST_FREE_SECOND_PROJECTIVE_POTENTIAL_OF_THE_ONE_ORIGINAL_HORIZONTAL_SECTION_IS_A_SINGLE_ORBIT_FUNCTION_READ_IN_EV_H0E44174539_M114
import TOD2_FORWARD_KN_ACTUAL_THE_ONE_REAL_ADM_END_WITNESSES_ARBITRARILY_LARGE_SIGNED_SECOND_POTENTIAL_ON_THE_ORIGINAL_ORBIT_BEFORE_ANY_SECTION_SPINOR_OR_COMPLETE_END_GEOMETRY_RAW_M117
namespace EMClassification.Tod3.Recovery
open Set Filter Function MeasureTheory Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux
open scoped Topology ContDiff BigOperators Manifold
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
 [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S] [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_whole_original_orbit_of_the_standard_outer_communications_domain_is_preconnected_without_any_future_slice_or_choice_of_end_model
    (H:ClassificationInput (M:=M) (S:=S)):
    IsPreconnected (Set.univ:Set (OrbitSpace H.flow H.outside)):=by
  let _:SimplyConnectedSpace H.outside:=H.actualOutside_simplyConnected
  let π:H.outside→OrbitSpace H.flow H.outside:=Quotient.mk (orbitSetoid H.flow H.outside)
  have sur:Function.Surjective π:=H.actualOutsideOrbitOpenProjection.surjective
  have cont:Continuous π:=H.actualOutsideOrbitOpenProjection.continuous
  have cv:π '' (univ:Set H.outside)=univ:=image_univ.trans (range_eq_univ.mpr sur)
  exact cv ▸ isPreconnected_univ.image π cont.continuousOn

theorem kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential
    (H:ClassificationInput (M:=M) (S:=S)) {τ:ℝ} (D:RestActualOriginalPhysicalEndReceipt H τ)
    (σ:OrbitSpace H.flow H.outside→H.actualOutsideOpen) (sec:∀q,H.actualOrbitProjection (σ q)=q)
    (mass:0<D.sameADMMass):
    let po:=fun q=> -(knActualDiracSecondPotentialOnTheGenuineSection H D σ q).re
    po=knActualPhysicalOriginalRadialPotential H D ∧
      IsPreconnected (Set.univ:Set (OrbitSpace H.flow H.outside)) ∧ ∀b:ℝ,∃q,b<po q:=by
  intro po
  have eq:po=knActualPhysicalOriginalRadialPotential H D:=by
    funext q
    have r:=kn_actual_the_same_real_second_potential_is_read_on_every_representative_of_the_original_orbit_without_any_boundedness_or_smoothness_of_the_section_clock H D (σ q)
    rw [sec q] at r
    exact r.symm
  exact ⟨eq,kn_actual_the_whole_original_orbit_of_the_standard_outer_communications_domain_is_preconnected_without_any_future_slice_or_choice_of_end_model H,
    eq.symm ▸ kn_actual_the_same_physical_ADM_end_itself_contains_orbits_of_arbitrarily_large_positive_signed_Ernst_potential_long_before_any_choice_of_horizontal_slice_spin_bundle_or_inner_cylinder H D mass⟩
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_whole_original_orbit_of_the_standard_outer_communications_domain_is_preconnected_without_any_future_slice_or_choice_of_end_model
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_radial_Dirac_scalar_of_any_true_section_of_the_original_marked_stationary_product_agrees_on_every_orbit_with_the_unbounded_same_ADM_potential
