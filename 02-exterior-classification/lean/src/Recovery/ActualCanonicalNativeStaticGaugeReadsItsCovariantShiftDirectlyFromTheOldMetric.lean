import integration_tod3.RecoveryActualVanishingTrueSpinCostInThePhysicalNativeRotatedChartForcesTheOriginalForwardSection
import integration_tod3.StationaryKillingFlat

/-! Use the manuscript's prescribed spatial primitive at s=0:
w_i=-D g_{0i}/(1+g_{00}). The true mixed slot of the transformed
metric then equals -w_i/D. Thus w_sp=-D X-flat follows from the
original metric, not from any guess about a gauge or model. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRotation StationaryRicci ChartCovariance StationaryTransform
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

def actualRecoveryNativeGaugeFromOldMetric (g:Cov2) (D:SpaceTimeModel→ℝ) (x:SpaceTimeModel) : V4:=
  Fin.cases (1-D x) (fun i=> -(D x/(1+g x 0 0))*g x 0 i.succ)

theorem actual_recovery_the_prescribed_native_gauge_is_smooth_from_the_original_cartesian_slots
    (g:Cov2) (D:SpaceTimeModel→ℝ) (Ω:Set SpaceTimeModel)
    (d:ContDiffOn ℝ ∞ D Ω) (g0:∀i,ContDiffOn ℝ ∞ (fun v=>g v 0 i) Ω) (away:∀v∈Ω,1+g v 0 0≠0)
    (i:Ix4):ContDiffOn ℝ ∞ (fun v=>actualRecoveryNativeGaugeFromOldMetric g D v i) Ω := by
  refine Fin.cases ?_ (fun i=>?_) i
  · exact contDiffOn_const.sub d
  · exact ((d.div (contDiffOn_const.add (g0 0)) away).neg).mul (g0 i.succ)

theorem actual_recovery_stationary_time_flat_reads_zero_row (g:FourMatrix) (i:Ix4) :
    stationaryFlat g stationTime i=g 0 i := by
  simp [stationaryFlat,Matrix.vecMul,dotProduct,stationTime]

theorem actual_recovery_prescribed_physical_gauge_reads_the_mixed_native_rank_metric
    (g:Cov2) (D:SpaceTimeModel→ℝ) (y:SpaceTimeModel) (dp:D y≠0) (safe:1+g y 0 0≠0) (i:Ix3) :
    let w:=actualRecoveryNativeGaugeFromOldMetric g D
    w y i.succ= -D y*(actualRankMetric (g y) stationTime (w y) (D y)) 0 i.succ := by
  intro w
  have time:(∑j:Ix4,stationTime j*w y j)=1-D y:=by simp [stationTime,w,actualRecoveryNativeGaugeFromOldMetric]
  have f:stationaryNorm (g y) stationTime= -(g y 0 0):=by simp [stationaryNorm,dotProduct,stationTime,actual_recovery_stationary_time_flat_reads_zero_row]
  have eq:=congrFun (actual_rank_Killing_flat (g y) stationTime (w y) (D y) dp time) i.succ
  change stationaryFlat (actualRankMetric (g y) stationTime (w y) (D y)) stationTime i.succ=
    stationaryFlat (g y) stationTime i.succ-stationaryNorm (g y) stationTime*w y i.succ/D y at eq
  rw [actual_recovery_stationary_time_flat_reads_zero_row,actual_recovery_stationary_time_flat_reads_zero_row,f] at eq
  rw [eq]
  change -(D y/(1+g y 0 0))*g y 0 i.succ= -D y*(g y 0 i.succ-(-g y 0 0)*(-(D y/(1+g y 0 0))*g y 0 i.succ)/D y)
  field_simp [safe,dp];ring

theorem actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node
    (G:Cov2) (y:SpaceTimeModel) (conn:MetricConnectionAt G y) (lor:(G y).det<0) (sy:(G y).transpose=G y)
    (pos:∀v:Ix3→ℝ,v≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G y) v) (i:Ix3) :
    G y 0 i.succ=∑j:Ix3,restMassPhysicalSpatialBlock G y i j*actualRecoveryTrueProductShift G y j := by
  let X:=actualRecoveryTrueProductShift G y
  let h:=restMassPhysicalSpatialBlock G y
  have eq:=actual_recovery_forward_true_product_same_registered_metric_all_vectors G y conn lor sy pos (eAxis 0) (eAxis i.succ)
  change chartB G y (eAxis 0) (eAxis i.succ)= -((restMassTrueGraphLapse G y)^2)*(eAxis 0) 0*(eAxis i.succ) 0+
    endMatrixPair h (actualRecoveryTrueSpatialPart (eAxis 0)+(eAxis 0) 0 • X)
    (actualRecoveryTrueSpatialPart (eAxis i.succ)+(eAxis i.succ) 0 • X) at eq
  have a0:actualRecoveryTrueSpatialPart (eAxis 0)=0:=rest_actual_graph_projection_axis0
  have ai:actualRecoveryTrueSpatialPart (eAxis i.succ)=endUnitAxis i:=by
    apply PiLp.ext;intro j
    change (if j.succ=i.succ then (1:ℝ) else 0)=(if i=j then 1 else 0)
    simp only [Fin.succ_inj,eq_comm]
  have tt:(eAxis 0) 0=(1:ℝ):=by simp [eAxis]
  have tsi:(eAxis i.succ) 0=(0:ℝ):=by simp [eAxis,Ne.symm (Fin.succ_ne_zero i)]
  rw [chartB_axes,a0,ai,tt,tsi,one_smul,zero_smul,zero_add,add_zero,mul_zero,zero_add] at eq
  have sym (j:Ix3):h j i=h i j:=congrArg (fun A:FourMatrix=>A i.succ j.succ) sy
  rw [eq]
  change (∑j:Ix3,∑k:Ix3,h j k*X j*(if i=k then 1 else 0))=∑j:Ix3,h i j*X j
  simp [mul_ite,sym]

#print axioms actual_recovery_the_prescribed_native_gauge_is_smooth_from_the_original_cartesian_slots
#print axioms actual_recovery_prescribed_physical_gauge_reads_the_mixed_native_rank_metric
#print axioms actual_recovery_the_true_mixed_metric_row_is_the_covariant_spatial_shift_at_every_node
end
end EMClassification.Tod3.Recovery