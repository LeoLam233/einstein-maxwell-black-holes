import TOD2_REALIZATION_KN_ACTUAL_NATIVE_NONPOLAR_PHYSICAL_ELECTROVAC_R5
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_NONPOLAR_DENSE_ALL_RADIAL_CARRIERS
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_OBSERVER_CONE
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_METRIC_SMOOTH_R2
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SIGNED_FARADAY_SMOOTH
import TOD2_REALIZATION_ACTUAL_PHYSICAL_ELECTROVAC_EXTENDS_FROM_NATIVE_DENSE_SET_R5

/-! The same actual signed KN metric and field satisfy both equations
also at each true polar point and both sides of the true outer root. -/
namespace EMClassification.KNConverse
open Set Function Filter TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
local notation "E" => SpaceTimeModel

theorem kn_actual_native_whole_signed_physical_fields_solve_at_both_poles_and_through_root
    (P:Parameters) (ε Qe Qm ρ:ℝ) (C:P.charge=physicalTotalKNCharge Qe Qm)
    (eps:ε^2=1) (ρ0:0<ρ) (ρp:ρ<outer P)
    (B:∀r∈Ioo (outer P-ρ) (outer P+ρ),
      -radialA P r<radialDelta P r∧radialDelta P r≤radialA P r/2) :
    let U:=knSignedOpenRadial (outer P-ρ) (outer P+ρ)
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    PhysicalEquations (knActualNativeSignedMetric P U ε) (knActualNativeOpenFaraday P U Qe Qm) := by
  intro U
  let X:=KNTrueOpenProduct U
  let _ : ChartedSpace KNFourProductModel X:=knActualCarrierCharts U
  let _ : IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ X:=kn_actual_original_carrier_smooth U
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let g:=knActualNativeSignedMetric P U ε
  let F:=knActualNativeOpenFaraday P U Qe Qm
  change PhysicalEquations g F
  have pos (r:U) : 0<r.val := by linarith only [r.property.1,ρp]
  have obs := kn_actual_open_product_observations_smooth_in_same_atlas U
  have gS : SmoothTwoTensor g:=kn_actual_native_signed_metric_is_smooth_in_every_ambient_chart P U ε obs pos
  have FS : SmoothTwoTensor F:=kn_actual_original_signed_native_faraday_is_smooth P U obs pos Qe Qm
  have L : LorentzSignature g :=
    (kn_actual_native_signed_observer_has_true_smooth_velocity_and_cone
      P (outer P-ρ) (outer P+ρ) ε eps (sub_pos.mpr ρp).le B).2.1
  exact converse_actual_physical_electrovac_extends_from_native_dense g F gS FS L
    {x:X | |x.2.2.val 2|<1} (kn_actual_native_nonpolar_is_dense_at_every_true_radius U)
    (fun p y Y N=>kn_actual_native_same_nonpolar_signed_fields_solve_in_any_original_atlas_chart
      P ε Qe Qm ρ C eps ρ0 ρp p y Y N)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_whole_signed_physical_fields_solve_at_both_poles_and_through_root
