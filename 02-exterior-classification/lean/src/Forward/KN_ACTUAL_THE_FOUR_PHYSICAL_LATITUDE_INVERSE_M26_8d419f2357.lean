import TOD2_REALIZATION_KN_ACTUAL_SHIFTED_CARTESIAN_DELTA_AND_DET_R2
import TOD2_REALIZATION_KN_ACTUAL_Q_PHYSICAL_METRIC_AND_FARADAY_AXES
import TOD2_REALIZATION_KN_ACTUAL_Q_CARTESIAN_EXACT_MFDERV_CHAIN_R2
import TOD2_REALIZATION_KN_ACTUAL_CARTESIAN_FARADAY_FROM_SAME_FIVE_SLOTS_R3
import TOD2_REALIZATION_ACTUAL_ORIENTED_HODGE_DESCENDS_FROM_SAME_CHART
import TOD2_REALIZATION_KN_ACTUAL_Q_DYONIC_SAME_ORIENTED_HODGE_R2

/-! Recover both dimensional model tensors from their literal latitude
inverse expressions after the same real Cartesian derivative. These
are equalities of all original matrices on the native chart. -/
namespace EMClassification.KNConverse
open Set Function Topology TopologicalSpace ConverseGlue Tod4
open EMClassification.Tod3.ChartCovariance
open scoped ContDiff Manifold Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
local notation "E" => SpaceTimeModel
set_option backward.isDefEq.respectTransparency false in
theorem kn_actual_dimensionful_cartesian_metric_and_signed_Maxwell_pencil_have_exact_latitude_coordinate_pulls
    (P:Parameters) (Qe Qm:ℝ) (x:knActualNativeQRoom (knExteriorOpenRadial P)) :
    let y:=knActualCartesianWrite P (knActualNativeQProductMap (knExteriorOpenRadial P) x)
    let h:=knActualQToShiftedCartesian P
    h x.val=y.val ∧ IsUnit (actualChartJacobian h x.val).det ∧
      actualCoordinatePull h (knActualCompactWrittenMetric P) x.val=actualKNWrittenMetric P x.val ∧
      actualCoordinatePull h (knActualCartesianWrittenFaraday P Qe Qm) x.val=knActualExplicitQFaraday P.spin Qe Qm x.val := by
  intro y h
  let U:=knExteriorOpenRadial P
  let X:=KNExteriorCarrier P
  let p:=knActualNativeQProductMap U
  let a:=(knActualCartesianWrite P).symm
  let _ : ChartedSpace KNFourProductModel X:=knActualExteriorProductCharts P
  let _ : ChartedSpace E X:=actualLinearReceivingChartedSpace knProductToPublishedModel
  let _ : ChartedSpace KNFourProductModel (KNTrueOpenProduct U):=knActualCarrierCharts U
  let _ : ChartedSpace E (KNTrueOpenProduct U):=actualLinearReceivingChartedSpace knProductToPublishedModel
  let L:=fderiv ℝ h x.val
  let J:=fluxTransferMatrix L
  have Hq:=kn_actual_Q_Cartesian_transition_smooth_at_original_nonpole P x.val x.property.2
  have jr:J=actualChartJacobian h x.val:=by
    ext i j
    exact (fluxTransferMatrix_apply L i j).trans
      (actual_axis_jacobian h x.val (Hq.differentiableAt (by simp)) i j).symm
  have rad : P.M<axisRead 1 x.val:=
    (kn_original_root_exact_and_nonnegative P (outer P)).2.2.trans_lt x.property.1
  have pos:0<J.det:=jr.symm ▸ (kn_actual_same_Q_to_Cartesian_derivative_has_positive_det P x.val x.property.2 rad).2
  have rev:a y=p x:=(knActualCartesianWrite P).symm_apply_apply _
  have chain (u:E):
      (mfderiv STModel STModel p x u:E)=
        (mfderiv STModel STModel a y (L u):E):=
    kn_actual_Q_writing_has_same_native_derivative_via_Cartesian P x u
  let G:=knActualCompactWrittenMetric P
  have d:knActualShiftedCompactDelta P (‖spatialOf y.val‖⁻¹)≠0:=
    (kn_actual_compact_radial_delta_positive_in_entire_Cartesian_exterior P y).ne'
  have g : actualKNWrittenMetric P x.val=J.transpose*G y.val*J:=by
    ext i j
    change actualKNWrittenMetric P x.val i j =
      ((fluxTransferMatrix L).transpose*G y.val*fluxTransferMatrix L) i j
    rw [fluxTransferMatrix_pair G y.val L i j]
    have A:=(kn_actual_native_Q_reads_original_metric_and_both_Faraday_axes P Qe Qm x i j).1
    have B:=kn_actual_compact_cartesian_written_metric_reads_native_pull P y d (L (eAxis i)) (L (eAxis j))
    let g₀ (z:X) (u v:E):ℝ:=knActualNativeBLMetric P z u v
    let L₀ (u:E):E:=mfderiv STModel STModel p x u
    let L₁ (u:E):E:=mfderiv STModel STModel a y (L u)
    change g₀ (p x) (L₀ (eAxis i)) (L₀ (eAxis j))=_ at A
    change g₀ (a y) (L₁ (eAxis i)) (L₁ (eAxis j))=_ at B
    exact A.symm.trans
      ((congrArg (fun z:X=>g₀ z (L₀ (eAxis i)) (L₀ (eAxis j))) rev.symm).trans
        ((congrArg₂ (g₀ (a y)) (chain (eAxis i)) (chain (eAxis j))).trans B))
  have both (q b:ℝ) :
      knActualExplicitQFaraday P.spin q b x.val=
        J.transpose*knActualCartesianWrittenFaraday P q b y.val*J:=by
    ext i j
    change knActualExplicitQFaraday P.spin q b x.val i j =
      ((fluxTransferMatrix L).transpose*knActualCartesianWrittenFaraday P q b y.val*fluxTransferMatrix L) i j
    rw [fluxTransferMatrix_pair (knActualCartesianWrittenFaraday P q b) y.val L i j]
    have A:=(kn_actual_native_Q_reads_original_metric_and_both_Faraday_axes P q b x i j).2
    have B:=kn_actual_same_Cartesian_inverse_pulls_actual_Faraday_bilinear P q b y (L (eAxis i)) (L (eAxis j))
    let F₀ (z:X) (u v:E):ℝ:=knActualNativeBLFaraday P q b z u v
    let L₀ (u:E):E:=mfderiv STModel STModel p x u
    let L₁ (u:E):E:=mfderiv STModel STModel a y (L u)
    change F₀ (p x) (L₀ (eAxis i)) (L₀ (eAxis j))=_ at A
    change F₀ (a y) (L₁ (eAxis i)) (L₁ (eAxis j))=_ at B
    exact A.symm.trans
      ((congrArg (fun z:X=>F₀ z (L₀ (eAxis i)) (L₀ (eAxis j))) rev.symm).trans
        ((congrArg₂ (F₀ (a y)) (chain (eAxis i)) (chain (eAxis j))).trans B))
  have yy:h x.val=y.val:=(kn_actual_q_to_shifted_cartesian_same_write P x).symm
  refine ⟨yy,jr ▸ isUnit_iff_ne_zero.mpr pos.ne',?_,?_⟩
  · change (actualChartJacobian h x.val).transpose*G (h x.val)*actualChartJacobian h x.val=_
    rw [←jr,yy];exact g.symm
  · change (actualChartJacobian h x.val).transpose*knActualCartesianWrittenFaraday P Qe Qm (h x.val)*actualChartJacobian h x.val=_
    rw [←jr,yy];exact (both Qe Qm).symm

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_dimensionful_cartesian_metric_and_signed_Maxwell_pencil_have_exact_latitude_coordinate_pulls
