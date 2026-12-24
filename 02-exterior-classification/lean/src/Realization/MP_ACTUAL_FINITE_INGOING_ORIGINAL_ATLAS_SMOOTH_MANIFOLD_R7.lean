import TOD2_REALIZATION_MP_ACTUAL_FINITE_INGOING_ORIGINAL_ATLAS_TOPOLOGY_R2
import TOD2_REALIZATION_MP_ACTUAL_ORIGINAL_COLLAR_INVERSE_OVERLAP_SMOOTH_R8
import TOD2_REALIZATION_ACTUAL_GLUE_MANIFOLD_FROM_SAME_OVERLAPS_R3

/-! The same actual finite puncture attachment is a genuine
smooth 4-manifold, with its true old Cartesian open exterior
and native signed collars. There is no substitute abstract
smooth structure or new marking on the overlap. -/
namespace EMClassification.MPCenters
open Set Function TopologicalSpace KNConverse ConverseGlue
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
local notation "E" => SpaceTimeModel
variable {k:ℕ}

theorem mp_actual_finite_same_ingoing_atlas_gives_original_smooth_manifold
    (P:MPCenters k) (δ:ℝ) (D:∀i j:Fin k,i≠j→2*δ<‖P.center i-P.center j‖)
    (w:Fin k→ℝ) (p:∀i,0<w i) (W:∀i,w i≤δ) (n:KNUnitDirection)
    (sep:∀(i:Fin k) (r:ℝ),r∈Ioo (0:ℝ) (w i)→
      ∀n:KNUnitDirection,∀j:Fin k,j≠i→P.actualMPBlowupPosition i r n.val≠P.center j) :
    let U:=fun j:Fin k=>knSignedOpenRadial (-(w j)) (w j)
    let C:=fun j:Fin k=>MPActualSignedCollar (w j)
    let e:=P.mpActualFiniteIngoingTransitions w p n sep
    let _ : ∀j:Fin k,ChartedSpace KNFourProductModel (C j):=fun j=>knActualCarrierCharts (U j)
    let _ : ∀j:Fin k,ChartedSpace E (C j):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
    T2Space (Space e)∧SecondCountableTopology (Space e)∧IsManifold STModel ∞ (Space e) := by
  intro U C e
  let _ : ∀j:Fin k,ChartedSpace KNFourProductModel (C j):=fun j=>knActualCarrierCharts (U j)
  let _ : ∀j:Fin k,ChartedSpace E (C j):=fun _=>actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ∀j:Fin k,IsManifold (modelWithCornersSelf ℝ KNFourProductModel) ∞ (C j):=
    fun j=>kn_actual_original_carrier_smooth (U j)
  let _ : ∀j:Fin k,IsManifold STModel ∞ (C j):=
    fun _=>actual_linear_receiving_atlas_has_same_smooth_transition knProductToPublishedModel
  let _ : ChartedSpace E (Space e):=originalGluedChartedSpace e
  change T2Space (Space e)∧SecondCountableTopology (Space e)∧IsManifold STModel ∞ (Space e)
  obtain ⟨H,S⟩:=P.mp_actual_original_finite_ingoing_attachment_is_Hausdorff_and_second_countable
    δ D w p W n sep
  refine ⟨H,S,original_glued_actual_smooth_manifold e ?_ ?_⟩
  · exact fun j=>P.mp_actual_native_signed_to_original_exterior_smoothOn j 1 (w j) (p j) n (sep j)
  · exact fun j=>P.mp_actual_original_exterior_to_native_signed_inverse_smoothOn j 1 (w j) (p j) n (sep j)

end
end EMClassification.MPCenters
#print axioms EMClassification.MPCenters.mp_actual_finite_same_ingoing_atlas_gives_original_smooth_manifold
