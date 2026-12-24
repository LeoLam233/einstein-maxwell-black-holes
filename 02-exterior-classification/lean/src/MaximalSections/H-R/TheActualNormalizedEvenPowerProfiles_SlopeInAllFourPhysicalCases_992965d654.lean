import C30RTod5TheActualScaledPowerComparisonHeightAndItsStationaryTimeTranslationHaveTheLiteralNativeSlopeAndConormalClockGermR2
import C30RTod5TheActualRindlerPowerGraphPaysBothQuantitativeMeanCurvatureMarginsOnItsOwnWholeFixedRatioAnnulusR4
import C30RTod5TheRealDegenerateRatioBandRetainsBothPhysicalBarrierCurvatureSignsFromItsActualFirstJetErrorR2

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.SpinClifford Tod3.ChartCovariance Tod3.StationaryRicci
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

/-- The positive gravity power graph in the true receiving ratio
a priori has two possible time orientations. The actual conormal
graph slope picks the corresponding one of the two measured signs. -/
theorem c30rTod5_the_true_nondegenerate_power_coefficient_reads_exactly_both_scaled_slopes_in_the_actual_time_orientation
    (ε k p σ a:ℝ)(z:SpaceTimeModel)(rp:0<z 1):
    c30rHeightSlope (fun y:SpaceModel=> (σ*(a*(-k))*ε^p)*(y 0)^p) z=
      fun i:Ix3=>if i=0 then c30rTod5ActualNondegenerateScaledPowerSlope k p (σ*a*ε^p) (z 1) else 0:=by
  funext i
  rw [c30rTod5_one_actual_rescaled_power_has_its_exact_native_graph_slope_at_every_positive_real_ratio _ _ z rp]
  split <;> simp only [c30rTod5ActualNondegenerateScaledPowerSlope] <;> ring

/-- For the cylindrical model the true stationarity time is divided
by the physical dilation. This is exactly the factor changing the
power price from the inverse-radius p power to ε^(1-p). -/
theorem c30rTod5_the_true_extreme_power_coefficient_reads_exactly_both_scaled_slopes_after_the_real_time_dilation
    (ε k p σ a:ℝ)(ep:0<ε)(z:SpaceTimeModel)(rp:0<z 1):
    c30rHeightSlope (fun y:SpaceModel=> ((ε*σ)*(a*k)*ε^(-p))*(y 0)^(-p)) z=
      fun i:Ix3=>if i=0 then c30rTod5DegenerateScaledPowerSlope k p (σ*a*ε^(1-p)) (z 1) else 0:=by
  funext i
  rw [c30rTod5_one_actual_rescaled_power_has_its_exact_native_graph_slope_at_every_positive_real_ratio _ _ z rp]
  have E:ε^(1-p)=ε*ε^(-p):=by
    rw [sub_eq_add_neg,Real.rpow_add ep,Real.rpow_one]
  split <;> simp only [c30rTod5DegenerateScaledPowerSlope,E] <;> ring

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_nondegenerate_power_coefficient_reads_exactly_both_scaled_slopes_in_the_actual_time_orientation
#print axioms EMClassification.Tod4.c30rTod5_the_true_extreme_power_coefficient_reads_exactly_both_scaled_slopes_after_the_real_time_dilation
