import TOD2_FORWARD_KN_ACTUAL_EACH_ORIGINAL_ERNST_ROOM_MEASURES_ITS_NATIVE_AND_LOCAL_ELECTROVAC_KILLING_EXTERIORS_IN_THE_SAME_NORMAL_FRAME_WITH_THE_R_H38B48547AF_M102
import TOD2_FORWARD_KN_ACTUAL_THE_TWO_PRE_RIGIDITY_BRACKET_CORRECTIONS_TO_THE_STATIONARY_LAPSE_ROW_COMBINE_INTO_ONE_NEGATIVE_HALF_LAPSE_TIMES_THE_REAL_SHIFT_CROSS_CURVATURE_M96
namespace EMClassification.Tod3.Recovery
open Tod4 RestHarmonic SpinClifford SpinEnd PairedGeometry SwitchedFlux StationaryRotation StationaryTransform StationaryRicci ChartCovariance KNConverse
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem kn_actual_the_original_metric_time_time_slot_is_exactly_the_full_shift_norm_minus_lapse_square_in_any_true_stationary_lorentz_tetrad
    (A J:FourMatrix) (N:ℝ) (X:V3) (gram:ηLorentzFour=J.transpose*A*J)
    (time:J *ᵥ horizontalFrameY N X=frameUnit 0):A 0 0=sq3 X-N^2:=by
  have val:=frameTwoEval_pull J A (horizontalFrameY N X) (horizontalFrameY N X)
  rw [←gram,time] at val
  have tz:frameTwoEval A (frameUnit 0) (frameUnit 0)=A 0 0:=by
    simp [frameTwoEval_read,frameUnit,Pi.single_apply,mul_ite,ite_mul]
  rw [tz] at val
  rw [←val]
  simp [frameTwoEval_read,ηLorentzFour,mpChartDiagonal,horizontalFrameY,sq3,dot3,Fin.sum_univ_succ]; ring
end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_the_original_metric_time_time_slot_is_exactly_the_full_shift_norm_minus_lapse_square_in_any_true_stationary_lorentz_tetrad
