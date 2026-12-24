import TOD2_FORWARD_KN_ACTUAL_KEEPING_THE_SAME_ORIGINAL_SECTION_CLOCK_TRANSPORTS_THE_PRESCRIBED_PRIMITIVE_THROUGH_ANY_STATIONARY_TIME_SHEAR_WITH_ITS_EXACT_DEFECT_M39
import integration_tod3.RecoveryActualAllFourOriginalSectionJetsAreReadOnTheSameSmoothNativeTangentChart
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford StationaryRotation StationaryTransform StationaryRicci ChartCovariance
open scoped Topology ContDiff Manifold Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
local notation "E" => SpaceTimeModel

def knActualOriginalSectionPrimitiveCLM (B:ChartBilinear) (T:E) (dt:E→L[ℝ]ℝ) (d:ℝ):E→L[ℝ]ℝ:=
  (-(d/(1+B T T))) • B T+(1-d/(1+B T T)) • dt

def knActualOriginalSectionRankCLM (T:E) (w:E→L[ℝ]ℝ) (d:ℝ):E→L[ℝ]E:=
  ContinuousLinearMap.id ℝ E+(d⁻¹ • w).smulRight T

def knActualOriginalSectionTransformedMetricCLM (B:ChartBilinear) (T:E) (dt:E→L[ℝ]ℝ) (d:ℝ):ChartBilinear:=
  let j:=knActualOriginalSectionRankCLM T (knActualOriginalSectionPrimitiveCLM B T dt d) d
  d • B.bilinearComp j j

theorem kn_actual_the_native_stationary_rank_metric_expands_in_its_own_four_real_mixed_rows (g:FourMatrix) (w:StationaryTransform.V4) (d:ℝ) (i j:Ix4):
    actualRankMetric g stationTime w d i j=
      d*(g i j+(w i/d)*g 0 j+(g i 0+(w i/d)*g 0 0)*(w j/d)):=by
  let R:=rankTerm stationTime (fun k=>w k/d)
  have l(i j:Ix4):(R.transpose*g) i j=(w i/d)*g 0 j:=by
    simp [R,Matrix.mul_apply,Matrix.transpose_apply,rankTerm_slot,stationTime,ite_mul]
  have r(F:FourMatrix) (i j:Ix4):(F*R) i j=F i 0*(w j/d):=by
    simp [R,Matrix.mul_apply,rankTerm_slot,stationTime,mul_ite,ite_mul]
  change d*(((1+R).transpose*g*(1+R)) i j)=_
  rw [Matrix.transpose_add,Matrix.transpose_one,Matrix.add_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one]
  change d*((g i j+(R.transpose*g) i j)+((g+R.transpose*g)*R) i j)=_
  rw [l,r]
  change d*(g i j+w i/d*g 0 j+(g i 0+(R.transpose*g) i 0)*(w j/d))=_
  rw [l]

theorem kn_actual_the_rank_metric_from_one_true_old_metric_the_original_Killing_vector_and_the_original_clock_is_its_full_registered_four_matrix_in_every_adapted_tangent_frame
    (B:ChartBilinear) (L:E→L[ℝ]E) (T:E) (dt:E→L[ℝ]ℝ) (d:ℝ) (time:L (eAxis 0)=T) (clock:∀i,dt (L (eAxis i))=stationTime i) (i j:Ix4):
    let g:FourMatrix:=fun a b=>B (L (eAxis a)) (L (eAxis b))
    knActualOriginalSectionTransformedMetricCLM B T dt d (L (eAxis i)) (L (eAxis j))=
      actualRankMetric g stationTime (knActualPrimitiveOfSameSectionClock g d stationTime) d i j:=by
  intro g
  let w:=knActualOriginalSectionPrimitiveCLM B T dt d
  let v:=knActualPrimitiveOfSameSectionClock g d stationTime
  let A:=knActualOriginalSectionRankCLM T w d
  have pw(k:Ix4):w (L (eAxis k))=v k:=by
    change -(d/(1+B T T))*B T (L (eAxis k))+(1-d/(1+B T T))*dt (L (eAxis k))=_
    rw [clock,←time];rfl
  have col(k:Ix4):A (L (eAxis k))=L (eAxis k)+(v k/d) • L (eAxis 0):=by
    change L (eAxis k)+(d⁻¹*w (L (eAxis k))) • T=_
    rw [pw,time,div_eq_mul_inv,mul_comm]
  rw [kn_actual_the_native_stationary_rank_metric_expands_in_its_own_four_real_mixed_rows]
  change d*B (A (L (eAxis i))) (A (L (eAxis j)))=
    d*(g i j+(v i/d)*g 0 j+(g i 0+(v i/d)*g 0 0)*(v j/d))
  rw [col,col]
  simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_eq_mul]
  change d*(g i j+(v i/d)*g 0 j+(v j/d)*(g i 0+(v i/d)*g 0 0))=_
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_rank_metric_from_one_true_old_metric_the_original_Killing_vector_and_the_original_clock_is_its_full_registered_four_matrix_in_every_adapted_tangent_frame
