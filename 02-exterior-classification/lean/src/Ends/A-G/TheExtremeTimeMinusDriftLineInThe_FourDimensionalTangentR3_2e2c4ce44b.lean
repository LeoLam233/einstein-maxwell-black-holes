import C30RSeatEndsTheTrueHorizontalTimeDirectionOfTheSameExtremeRankOneMetricHasItsStrictNegativeSquareAndItsActualMovingAngularLegForEveryPositiveRadiusR2
import C30RSeatEndsEveryNonsingularPhysicalTerminalPullbackReadsTheTrueClockAndTheSameCanonicalErnstMetricOnAllRealStationaryTranslatesR2
import C30RTod5TheTrueUniformFourSlotErrorPreservesTheOriginalDensityClockSpatialBlockAndFullBilinearBoundR2
namespace EMClassification.C30RSeatEnds
open Set Function Filter Topology Matrix Tod3.ChartCovariance Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.Recovery Tod4
open scoped BigOperators Matrix Manifold Topology
noncomputable section
set_option autoImplicit false
local notation "E" => SpaceTimeModel
local notation "Ω" => (ℝ×ℝ)

def originalSharpExtremeTimeMinusDriftTangent (x:ℝ)(w:Ω):E:=
 originalChargedNativePhaseVector (1,0,-x • w)

theorem the_real_extreme_time_minus_drift_line_is_the_actual_tangent_of_the_same_written_metric_with_unit_time_and_its_exact_two_angular_entries
 {M:Type*}[TopologicalSpace M][ChartedSpace E M](X:E→M)(B:MetricField M)(z:E)(x:ℝ)(w:Ω):
 let G:=restMassActualNativeSpacetimeTensorPull X B z
 let v:=originalSharpExtremeTimeMinusDriftTangent x w
 v.ofLp=originalSharpExtremeTimelikeLine x w ∧
 B (X z) (mfderiv NativeSpaceTimeModel STModel X z v) (mfderiv NativeSpaceTimeModel STModel X z v)=
 frameTwoEval G (originalSharpExtremeTimelikeLine x w) (originalSharpExtremeTimelikeLine x w):=by
 intro G v
 have co:v.ofLp=originalSharpExtremeTimelikeLine x w:=by
   funext i;fin_cases i <;>simp [v,originalSharpExtremeTimeMinusDriftTangent,originalChargedNativePhaseVector,
      originalSharpExtremeTimelikeLine,chargedGaussianAngleInjection,eAxis,smul_eq_mul]
 have read(u t:E):
     B (X z) (mfderiv NativeSpaceTimeModel STModel X z u) (mfderiv NativeSpaceTimeModel STModel X z t)=chartB (restMassActualNativeSpacetimeTensorPull X B) z u t:=by
   let J:E→L[ℝ]E:=mfderiv NativeSpaceTimeModel STModel X z
   let K:ChartBilinear:=B (X z)
   change K (J u) (J t)=chartB (restMassActualNativeSpacetimeTensorPull X B) z u t
   symm
   conv_rhs=>rw [←sum_smul_eAxis u,←sum_smul_eAxis t]
   simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,chartB_eval]
   conv_rhs=>rw [Finset.sum_comm]
   apply Finset.sum_congr rfl
   intro a ha
   apply Finset.sum_congr rfl
   intro b hb
   change K (J (eAxis a)) (J (eAxis b))*(u a*t b)=_
   ring
 refine ⟨co,?_⟩
 rw [←co,read]
 exact (kn_actual_original_frame_matrix_on_real_coordinate_vectors_equals_the_continuous_tensor_on_the_same_vectors (restMassActualNativeSpacetimeTensorPull X B) z v.ofLp v.ofLp).symm
end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_real_extreme_time_minus_drift_line_is_the_actual_tangent_of_the_same_written_metric_with_unit_time_and_its_exact_two_angular_entries
