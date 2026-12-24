
import TOD2_REALIZATION_KN_ACTUAL_NATIVE_SHIFTED_CARTESIAN_FIVE_SLOTS_R5
import TOD2_REALIZATION_KN_ACTUAL_BL_NATIVE_FARADAY_R2

/-! The original two-form on the whole Cartesian exterior, including
the axes, read from the very same five genuine velocity slots. -/
namespace EMClassification.KNConverse
open Set Function Matrix ConverseGlue Topology TopologicalSpace
open scoped ContDiff Manifold Topology BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1850000
local notation "E" => SpaceTimeModel

def knActualCartesianFaradayNativeRows (P:Parameters) (Qe Qm:ℝ) (z:E) (u v:E) : ℝ:=
  let x:=knActualCartesianSpatialCL z
  let n:=WithLp.ofLp (originalActualEuclideanDirection x)
  let q:=‖x‖⁻¹
  let r:=‖x‖+P.M
  knNativeDyonicPencil P.spin r Qe Qm n
    (knActualShiftedCartesianBLSlots q n (axisRead 0 u) (WithLp.ofLp (knActualCartesianSpatialCL u)))
    (knActualShiftedCartesianBLSlots q n (axisRead 0 v) (WithLp.ofLp (knActualCartesianSpatialCL v)))

def knActualCartesianWrittenFaraday (P:Parameters) (Qe Qm:ℝ) : Cov2:=
  fun z i j=>knActualCartesianFaradayNativeRows P Qe Qm z (eAxis i) (eAxis j)

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_same_Cartesian_inverse_pulls_the_actual_Faraday_native_rows
    (P:Parameters) (Qe Qm:ℝ) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let f:=(knActualCartesianWrite P).symm
    ∀(z:knActualShiftedFourCartesianOpen P) (u v:E),
      knActualNativeBLFaraday P Qe Qm (f z) (mfderiv STModel STModel f z u)
        (mfderiv STModel STModel f z v)=knActualCartesianFaradayNativeRows P Qe Qm z.val u v := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let f:=(knActualCartesianWrite P).symm
  change ∀(z:knActualShiftedFourCartesianOpen P) (u v:E),_
  intro z u v
  let n:=WithLp.ofLp (originalActualEuclideanDirection (knActualCartesianSpatialCL z.val))
  have N : (f z).2.2.val=n:=(kn_actual_Cartesian_write_reads_time_radius_sphere P z).2.2
  have R : (f z).2.1.val=‖knActualCartesianSpatialCL z.val‖+P.M:=
    (kn_actual_Cartesian_write_reads_time_radius_sphere P z).2.1
  unfold knActualCartesianFaradayNativeRows
  rw [kn_actual_native_BL_Faraday_exact_same_g_differentials P Qe Qm,
    kn_actual_same_Cartesian_inverse_five_true_BL_tangent_slots P z u,
    kn_actual_same_Cartesian_inverse_five_true_BL_tangent_slots P z v]
  let d (w:E):KNModelVelocity:=knActualShiftedCartesianBLSlots (‖knActualCartesianSpatialCL z.val‖⁻¹)
    n (axisRead 0 w) (WithLp.ofLp (knActualCartesianSpatialCL w))
  change knNativeDyonicPencil P.spin (f z).2.1.val Qe Qm (f z).2.2.val (d u) (d v)=
    knNativeDyonicPencil P.spin (‖knActualCartesianSpatialCL z.val‖+P.M) Qe Qm n (d u) (d v)
  rw [R,N]

set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_same_Cartesian_inverse_pulls_actual_Faraday_bilinear
    (P:Parameters) (Qe Qm:ℝ) :
    let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
    let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
    let f:=(knActualCartesianWrite P).symm
    ∀(z:knActualShiftedFourCartesianOpen P) (u v:E),
      knActualNativeBLFaraday P Qe Qm (f z) (mfderiv STModel STModel f z u)
        (mfderiv STModel STModel f z v)=chartB (knActualCartesianWrittenFaraday P Qe Qm) z.val u v := by
  let _ : ChartedSpace KNFourProductModel (KNExteriorCarrier P):=knActualExteriorProductCharts P
  let _ : ChartedSpace E (KNExteriorCarrier P):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let f:=(knActualCartesianWrite P).symm
  change ∀(z:knActualShiftedFourCartesianOpen P) (u v:E),_
  intro z u v
  let B:E→L[ℝ]E→L[ℝ]ℝ:=knActualNativeBLFaraday P Qe Qm (f z)
  let D:E→L[ℝ]E:=mfderiv STModel STModel f z
  have A (i j:Ix4):B (D (eAxis i)) (D (eAxis j))=knActualCartesianWrittenFaraday P Qe Qm z.val i j:=
    kn_actual_same_Cartesian_inverse_pulls_the_actual_Faraday_native_rows P Qe Qm z (eAxis i) (eAxis j)
  change B (D u) (D v)=_
  rw [chartB_eval]
  conv_lhs=>rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [A,map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv_lhs=>rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_same_Cartesian_inverse_pulls_the_actual_Faraday_native_rows
#print axioms EMClassification.KNConverse.kn_actual_same_Cartesian_inverse_pulls_actual_Faraday_bilinear
