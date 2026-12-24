
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_FARADAY_FROM_SAME_FIVE_SLOTS_R3
import TOD2_REALIZATION_KN_ACTUAL_PUBLIC_FULL_CARTESIAN_POSITIVE_FRAME_R3
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_SPATIAL_JETS_RESTRICT_AFFINE_R3

/-! The one native dyonic field is the same linear combination
of electric and magnetic pencils; its zero spatial time column
reads the literal unit public stationary generator. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
local notation "E" => SpaceTimeModel

theorem kn_actual_same_writing_dyonic_F_is_linear_in_signed_charges
    (P:Parameters) (qe qm:ℝ) (z:knActualShiftedFourCartesianOpen P) (u v:E) :
    chartB (knActualCartesianWrittenFaraday P qe qm) z.val u v=
      qe*chartB (knActualCartesianWrittenFaraday P 1 0) z.val u v+
      qm*chartB (knActualCartesianWrittenFaraday P 0 1) z.val u v := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  have q (qe qm:ℝ) : chartB (knActualCartesianWrittenFaraday P qe qm) z.val u v=
      knActualCartesianFaradayNativeRows P qe qm z.val u v:=
    (kn_actual_same_Cartesian_inverse_pulls_actual_Faraday_bilinear P qe qm z u v).symm.trans
      (kn_actual_same_Cartesian_inverse_pulls_the_actual_Faraday_native_rows P qe qm z u v)
  rw [q qe qm,q 1 0,q 0 1]
  unfold knActualCartesianFaradayNativeRows knNativeDyonicPencil
  simp only [one_smul,zero_smul,zero_add,add_zero,_root_.add_apply,_root_.smul_apply,smul_eq_mul]

theorem kn_actual_public_Cartesian_write_sends_time_column_to_unit_stationary_slot
    (p:KNParameters) (z:knActualShiftedFourCartesianOpen p.toPhysicalConverse) :
    let U:=knActualPublishedKNOpen p
    let f:=(knActualCartesianWrite p.toPhysicalConverse).symm.trans (knActualPublishedBLRead p)
    let z₀:KNCarrier:=(f z).val
    let J:=mfderiv STModel KNLocalModel ((Subtype.val:U→KNCarrier)∘f) z
    KNslots z₀ (J (eAxis 0))=(1,0,0) := by
  intro U f z₀ J
  let P:=p.toPhysicalConverse
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  obtain ⟨B,A,C,_⟩:=kn_actual_published_Cartesian_frame_has_exact_slots_and_positive_orientation p z
  have R : B (eAxis 0)=J (eAxis 0):=congrArg (fun L:E→L[ℝ]TangentSpace KNLocalModel z₀=>L (eAxis 0)) A
  rw [←R,C]
  have D := kn_actual_same_Cartesian_inverse_five_true_BL_tangent_slots P z (eAxis 0)
  let a:=(knActualCartesianWrite P).symm
  let Q:=WithLp.ofLp (originalActualEuclideanDirection (knActualCartesianSpatialCL z.val))
  let R₀:=‖knActualCartesianSpatialCL z.val‖⁻¹
  change knActualNativeBLVelocity P (a z) (mfderiv STModel STModel a z (eAxis 0))=
    knActualShiftedCartesianBLSlots R₀ Q (axisRead 0 (eAxis 0)) (WithLp.ofLp (knActualCartesianSpatialCL (eAxis 0))) at D
  rw [D,(kn_actual_cartesian_projection_of_same_axes 0 0 0).1]
  change ( (axisRead 0 (eAxis 0)),spatialDot Q (0:Spatial),
    (fun i:Ix3=>R₀*(0-spatialDot Q (0:Spatial)*Q i)))=(1,0,0)
  simp [axisRead,eAxis,spatialDot]
  rfl

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_writing_dyonic_F_is_linear_in_signed_charges
#print axioms EMClassification.KNConverse.kn_actual_public_Cartesian_write_sends_time_column_to_unit_stationary_slot
