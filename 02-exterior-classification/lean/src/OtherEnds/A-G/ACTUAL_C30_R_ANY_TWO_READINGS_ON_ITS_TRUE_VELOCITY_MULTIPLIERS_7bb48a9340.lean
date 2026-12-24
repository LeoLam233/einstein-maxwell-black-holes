import TOD6_OTHER_END_ACTUAL_C30R_POSITIVELY_ORIENTED_REACHABILITY_ON_THE_ACTUAL_MAXIMAL_PHYSICAL_GEODESIC_IS_AN_EQUIVALENCE_RELATION_ON_ORIGINAL_SPACETIME_PHASES_R2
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
theorem two_marked_phases_on_one_actual_signed_maximal_geodesic_pay_the_exact_signed_parameter_difference_and_reciprocal_speed_for_the_direct_flight_between_the_marks
    (H:ClassificationInput (M:=M) (S:=S))(z w v:M×SpaceTimeModel)(r s d b:ℝ)
    (hr:r∈H.originalCenteredAffineDomain z)(hs:s∈H.originalCenteredAffineDomain z)(dp:0<d)(bp:0<b)
    (ru:H.originalCenteredAffinePhase z r=phaseScale d w)(rv:H.originalCenteredAffinePhase z s=phaseScale b v):
    (s-r)*d∈H.originalCenteredAffineDomain w ∧ 0<b/d ∧
      H.originalCenteredAffinePhase w ((s-r)*d)=phaseScale (b/d) v:=by
  obtain ⟨back,start⟩:=H.an_attained_positively_scaled_native_phase_reaches_the_original_launch_with_its_exact_inverse_velocity_multiplier_and_signed_return_time z w r d dp hr ru
  obtain ⟨dom,ph⟩:=H.restarting_the_original_maximal_geodesic_at_an_attained_positively_rescaled_physical_phase_keeps_its_exact_event_and_velocity_for_every_signed_time_of_the_restarted_geodesic
    w z (-r*d) d⁻¹ (inv_pos.mpr dp) back start s hs
  have eq:s/d⁻¹+-r*d=(s-r)*d:=by rw [div_inv_eq_mul];ring
  rw [eq] at dom ph
  refine ⟨dom,div_pos bp dp,ph.trans ?_⟩
  rw [rv]
  apply Prod.ext
  · rfl
  · change d⁻¹ • (b • v.2)=(b/d) • v.2
    rw [smul_smul,div_eq_mul_inv,mul_comm]
end ClassificationInput
end
end EMClassification
#print axioms EMClassification.ClassificationInput.two_marked_phases_on_one_actual_signed_maximal_geodesic_pay_the_exact_signed_parameter_difference_and_reciprocal_speed_for_the_direct_flight_between_the_marks
