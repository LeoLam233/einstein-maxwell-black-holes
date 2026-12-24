import TOD2_FORWARD_KN_ACTUAL_EVERY_UNSCALED_ORIGINAL_PHYSICAL_ADM_ERNST_CHART_PAYS_THE_TRUE_RADIAL_SCALAR_SLOPE_ONE_OVER_MASS_AND_RETURNS_THE_PHYSICAL_FAR_POSITIVE_BRANCH_M55
import TOD2_FORWARD_KN_ACTUAL_A_SCALAR_MASS_SLOPE_ON_EVERY_MOVING_RAY_YIELDS_ONE_UNIFORM_WHOLE_TAIL_BOUND_AND_ALL_CO_FINAL_OUTER_TRUNCATIONS_M70
import TOD2_FORWARD_KN_ACTUAL_THE_FULL_COMPLEX_ERNST_RAY_RECEIPT_SPECIALIZES_TO_ONE_UNIFORM_REAL_MASS_SLOPE_BEFORE_ANY_PHYSICAL_METRIC_OR_TWIST_CHART_DEFINITIONS_NEED_TO_UNFOLD_M71
namespace EMClassification.Tod3.Recovery
open Set Filter Function Metric RestHarmonic Tod4
open scoped Topology Manifold ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

variable {M S:Type*} [TopologicalSpace M] [TopologicalSpace S]
  [ChartedSpace SpaceTimeModel M] [ChartedSpace SpaceModel S]
  [IsManifold STModel ∞ M] [IsManifold CutModel ∞ S]

theorem kn_actual_the_genuine_unscaled_ADM_Ernst_potential_has_one_inverse_mass_bound_uniform_over_the_entire_marked_end_rather_than_separate_raywise_thresholds
    (H:ClassificationInput (M:=M) (S:=S)) (τ:ℝ) (D:RestActualOriginalPhysicalEndReceipt H τ)
    (pos:0<D.sameADMMass) (s:ℝ) (sC:D.cutRadius<s) (s0:0<s):
    let C:=D.A.toPhysicalChart
    let ψ:=restMassActualOriginalHarmonicTwist H D.twist D.a D.a0 D.m D.A.inverseChart
    let p:=fun x:SpaceModel=> -(knActualOriginalReducedSecondPotential (C.ernst ψ) (restTimeWrittenSlice τ x)).re
    ∀ε:ℝ,0<ε→∃R:ℝ,∀x:SpaceModel,R<‖x‖→|p x/‖x‖-D.sameADMMass⁻¹|<ε:=by
  intro C ψ p
  exact kn_actual_the_entire_same_reduced_complex_potential_ray_receipt_implies_a_uniform_all_angle_bound_on_its_true_real_scalar (C.ernst ψ) τ D.sameADMMass
    (kn_actual_the_unrescaled_original_H_in_its_true_ADM_chart_has_positive_unbounded_radial_potential_with_slope_inverse_mass_on_every_physical_end_direction H τ D pos s sC s0)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_genuine_unscaled_ADM_Ernst_potential_has_one_inverse_mass_bound_uniform_over_the_entire_marked_end_rather_than_separate_raywise_thresholds
