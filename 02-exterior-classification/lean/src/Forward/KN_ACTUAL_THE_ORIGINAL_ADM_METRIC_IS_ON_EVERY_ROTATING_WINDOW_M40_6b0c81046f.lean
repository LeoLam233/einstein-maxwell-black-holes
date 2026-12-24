import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_PURE_ELECTRIC_SPATIAL_HODGE_DENSITY_IGNORES_ARBITRARY_ROTATING_ADM_SHIFT_WITHOUT_ZERO_SHIFT_OR_RADIAL_TANGENCY_M40
import TOD2_FORWARD_KN_ACTUAL_THE_TRUE_FOUR_DIMENSIONAL_METRIC_AND_THE_HORIZONTAL_PRIMITIVE_FOLLOW_FROM_THE_DEVELOPED_SPATIAL_GRAM_AND_THE_REAL_ORBIT_SHIFT_M38

/-! Deduce the stationary shear decomposition from the true Lorentz
normal, the measured lapse, and the actual positive spatial block.
It is not an additional local coordinate-metric assumption. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic SpinClifford SpinEnd StationaryRicci StationaryTransform ChartCovariance PairedGeometry Inverse
open scoped Topology Matrix ContDiff BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4700000

theorem kn_actual_the_true_shear_on_a_four_velocity_keeps_its_time_and_adds_the_physical_shift_to_its_horizontal_part
    (X:SpaceModel) (v:Inverse.V4):
    let J:=knActualUnitDetADMShear X.ofLp
    (J *ᵥ v) 0=v 0 ∧ ∀i:Ix3,(J *ᵥ v) i.succ=v i.succ+v 0*X i := by
  intro J
  constructor
  · rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    simp [J,knActualUnitDetADMShear,fun i:Ix3=>Ne.symm (Fin.succ_ne_zero i)]
  · intro i
    rw [Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    simp [J,knActualUnitDetADMShear,mul_comm,add_comm]

theorem kn_actual_the_physical_block_metric_reads_its_one_time_and_all_spatial_legs_on_the_original_tangent_frame
    (N:ℝ) (h:SpinRealMatrix) (v w:Inverse.V4):
    frameTwoEval (actualRecoveryStaticBlock (N^2) h) v w=
      -N^2*v 0*w 0+endMatrixPair h (WithLp.toLp 2 (fun i:Ix3=>v i.succ)) (WithLp.toLp 2 (fun i:Ix3=>w i.succ)) := by
  rw [frameTwoEval_read]
  simp [actualRecoveryStaticBlock,endMatrixPair,Fin.sum_univ_succ]
  ring

theorem kn_actual_the_entire_genuine_original_ADM_metric_is_the_unit_determinant_shear_of_its_actual_normal_lapse_and_spatial_metric
    (G:Cov2) (x:SpaceTimeModel) (conn:MetricConnectionAt G x) (lor:(G x).det<0) (sy:(G x).transpose=G x)
    (pos:∀k:Tangent,k≠0→0<spinPhysicalQuadratic (restMassPhysicalSpatialBlock G x) k):
    let N:=restMassTrueGraphLapse G x
    let X:=actualRecoveryTrueProductShift G x
    let J:=knActualUnitDetADMShear X.ofLp
    G x=J.transpose*actualRecoveryStaticBlock (N^2) (restMassPhysicalSpatialBlock G x)*J := by
  intro N X J
  have space (v:Inverse.V4):WithLp.toLp 2 (fun i:Ix3=>(J *ᵥ v) i.succ)=
      actualRecoveryTrueSpatialPart (WithLp.toLp 2 v)+v 0 • X:=by
    apply PiLp.ext
    intro i
    exact (kn_actual_the_true_shear_on_a_four_velocity_keeps_its_time_and_adds_the_physical_shift_to_its_horizontal_part X v).2 i
  have eq (v w:Inverse.V4):frameTwoEval (G x) v w=frameTwoEval (J.transpose*actualRecoveryStaticBlock (N^2) (restMassPhysicalSpatialBlock G x)*J) v w:=by
    rw [kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors,
      actual_recovery_forward_true_product_same_registered_metric_all_vectors G x conn lor sy pos,frameTwoEval_pull,
      kn_actual_the_physical_block_metric_reads_its_one_time_and_all_spatial_legs_on_the_original_tangent_frame,
      show (J *ᵥ v) 0=v 0 from (kn_actual_the_true_shear_on_a_four_velocity_keeps_its_time_and_adds_the_physical_shift_to_its_horizontal_part X v).1,
      show (J *ᵥ w) 0=w 0 from (kn_actual_the_true_shear_on_a_four_velocity_keeps_its_time_and_adds_the_physical_shift_to_its_horizontal_part X w).1,space,space]
  ext i j
  simpa only [frameTwoEval_axes] using eq (frameUnit i) (frameUnit j)

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_entire_genuine_original_ADM_metric_is_the_unit_determinant_shear_of_its_actual_normal_lapse_and_spatial_metric
