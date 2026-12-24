import TOD2_REALIZATION_KN_ACTUAL_NATIVE_FULL_BL_NONPOLAR_ORIGINAL_ELECTROVAC_R4
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_NONPOLAR_DENSE_ALL_RADIAL_CARRIERS
import TOD2_REALIZATION_ACTUAL_PHYSICAL_ELECTROVAC_EXTENDS_FROM_NATIVE_DENSE_SET_R5

/-! All original BL radii and both poles solve on the same native
manifold, by density across the genuine closed polar axes. -/
namespace EMClassification.KNConverse
open Set Function Filter TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
local notation "E" => SpaceTimeModel

theorem kn_actual_native_full_BL_whole_original_electrovac
    (P:Parameters) (Qe Qm:ℝ) (C:P.charge=physicalTotalKNCharge Qe Qm) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    PhysicalEquations (knActualNativeBLMetric P) (knActualNativeBLFaraday P Qe Qm) := by
  let X:=KNExteriorCarrier P
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : IsManifold STModel ∞ X:=kn_actual_original_exterior_has_published_four_axis_manifold P
  let g:=knActualNativeBLMetric P
  let F:=knActualNativeBLFaraday P Qe Qm
  change PhysicalEquations g F
  have ⟨gS,hLor,_⟩:=kn_actual_original_native_BL_exterior_is_globally_hyperbolic P
  have FS : SmoothTwoTensor F:=kn_actual_original_BL_native_faraday_is_smooth P
    (kn_actual_native_observations_smooth_in_published_atlas P) Qe Qm
  exact converse_actual_physical_electrovac_extends_from_native_dense g F gS FS hLor
    {x:X | |x.2.2.val 2|<1} (kn_actual_native_nonpolar_is_dense_at_every_true_radius (knExteriorOpenRadial P))
    (fun p y hz N=>kn_actual_native_full_BL_nonpolar_original_electrovac P Qe Qm C p y hz N)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_full_BL_whole_original_electrovac
