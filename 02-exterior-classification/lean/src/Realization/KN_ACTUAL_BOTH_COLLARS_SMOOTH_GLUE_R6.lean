import TOD2_REALIZATION_KN_ACTUAL_SIGNED_PHYSICAL_OVERLAP_SMOOTH_R4
import TOD2_REALIZATION_ACTUAL_GLUE_MANIFOLD_FROM_SAME_OVERLAPS_R3
import TOD2_REALIZATION_KN_ACTUAL_SPHERICAL_COLLARS_HAUSDORFF_R7

/-! The smooth manifold of the physical Kerr–Newman converse
is built on the original quotient, with the same two signed
collars and original exterior embeddings. -/
namespace EMClassification.KNConverse
open Set TopologicalSpace Function Topology
open EMClassification.ConverseGlue
open scoped Manifold ContDiff
noncomputable section
set_option autoImplicit false

theorem kn_actual_both_original_physical_collars_glue_smooth
    (P:Parameters) (lo hi:ℝ) (hl:lo<outer P) (hh:outer P<hi) :
    let X := KNExteriorCarrier P
    let K := KNSignedCollarCarrier lo hi
    let E := knOriginalAllSignedTransitions P lo hi hl hh
    let _ : ChartedSpace KNFourProductModel X := knActualExteriorProductCharts P
    let _ : ChartedSpace KNFourProductModel K := knActualSignedProductCharts lo hi
    let _ : ChartedSpace KNFourProductModel (Space E) := originalGluedChartedSpace E
    IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (Space E) := by
  let X := KNExteriorCarrier P
  let K := KNSignedCollarCarrier lo hi
  let E := knOriginalAllSignedTransitions P lo hi hl hh
  let I := modelWithCornersSelf ℝ KNFourProductModel
  let _ : ChartedSpace KNFourProductModel X := knActualExteriorProductCharts P
  let _ : ChartedSpace KNFourProductModel K := knActualSignedProductCharts lo hi
  let _ : IsManifold I ∞ X := kn_actual_exterior_carrier_manifold P
  let _ : IsManifold I ∞ K := kn_actual_signed_carrier_manifold lo hi
  exact original_glued_actual_smooth_manifold E
    (fun i=>(kn_actual_same_signed_collar_transition_smooth P (knCollarSign i) lo hi hl hh).1)
    (fun i=>(kn_actual_same_signed_collar_transition_smooth P (knCollarSign i) lo hi hl hh).2)

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_both_original_physical_collars_glue_smooth
