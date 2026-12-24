import TOD2_REALIZATION_KN_ACTUAL_Q_BL_FAR_ELECTROVAC_DATA
import TOD2_REALIZATION_ACTUAL_PHYSICAL_EQUIVALENT_REGULAR_SOURCE_CHART
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_EXTERIOR_GLOBAL_HYPERBOLICITY_R9
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_FARADAY_SMOOTH

/-! The entire original native BL nonpolar region satisfies its
own electrovac equations in every real receiving chart. -/
namespace EMClassification.KNConverse
open Set Function Filter TopologicalSpace ConverseGlue EMClassification.Tod3.ChartCovariance
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
local notation "E" => SpaceTimeModel

theorem kn_actual_native_Q_reads_original_metric_and_both_Faraday_axes
    (P:Parameters) (Qe Qm:ℝ) :
    let U:=knExteriorOpenRadial P
    let X:=KNExteriorCarrier P
    let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
    let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
    let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
    let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let f:=knActualNativeQProductMap U
    ∀(z:knActualNativeQRoom U) (i j:Ix4),
      knActualNativeBLMetric P (f z) (mfderiv STModel STModel f z (eAxis i))
        (mfderiv STModel STModel f z (eAxis j))=actualKNWrittenMetric P z.val i j∧
      knActualNativeBLFaraday P Qe Qm (f z) (mfderiv STModel STModel f z (eAxis i))
        (mfderiv STModel STModel f z (eAxis j))=knActualExplicitQFaraday P.spin Qe Qm z.val i j := by
  intro U X
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  change let f:=knActualNativeQProductMap U;∀(z:knActualNativeQRoom U) (i j:Ix4),_
  intro f z i j
  let O:=actualKNPositiveOrientationBox (outer P)
  have rp (x:E) (X:x∈(knActualNativeQRoom U:Set E)) : 0<axisRead 1 x:=
    (kn_offshell_actual_written_exterior_positivity P x (show x∈O from X)).1
  let J:=knActualNativeOpenVelocity U (f z)
  let di:E:=mfderiv STModel STModel f z (eAxis i)
  let dj:E:=mfderiv STModel STModel f z (eAxis j)
  let r:=axisRead 1 z.val
  let q:=axisRead 2 z.val
  let φ:=axisRead 3 z.val
  let n:=knActualPositiveLatSphere q φ
  have H:=kn_actual_native_Q_product_differential_has_its_own_true_five_slots U z
  change knActualWholeSphereExteriorBilinear (radialA P r) P.spin (radialDelta P r) n (J di) (J dj)=_∧
    knNativeDyonicPencil P.spin r Qe Qm n (J di) (J dj)=_
  have Di : J di=((axisRead 0 (eAxis i),axisRead 1 (eAxis i)),
    knActualPositiveLatVelocity q φ (axisRead 2 (eAxis i)) (axisRead 3 (eAxis i))) := H (eAxis i)
  have Dj : J dj=((axisRead 0 (eAxis j),axisRead 1 (eAxis j)),
    knActualPositiveLatVelocity q φ (axisRead 2 (eAxis j)) (axisRead 3 (eAxis j))) := H (eAxis j)
  rw [Di,Dj]
  exact ⟨kn_native_Q_original_BL_metric_matches_true_exterior_written_rows P z.val (rp z.val z.property) z.property.2 i j,
    kn_native_Q_explicit_both_charge_fields_match_BL_physical_tangent_axes
      P Qe Qm z.val z.property.2 (rp z.val z.property) i j⟩

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_native_Q_reads_original_metric_and_both_Faraday_axes
