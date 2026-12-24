import C30RTod5TheActualTwoMetricUnitsOfTheSameFiniteTimeMeasureTheExactDualSquareAndSamePhysicalAngleR2
import integration_tod3.RestActualNativeJacobiForceCovariance

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.RestHarmonic
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false
local notation "V₄" => SpaceTimeModel

/-- The regular (logarithmic) clock is not asked to be temporal
independently. Its true covector is transported by an isometric
four-frame which already includes the exact physical radius scale. -/
theorem c30rTod5_the_same_physical_comparison_clock_supplies_its_positive_regular_dual_square_and_measured_angle_without_a_second_temporality_assumption
    (G B:Cov2)(φ t:V₄→ℝ)(z p:V₄)
    (I:V₄≃L[ℝ]V₄)(c:ℝ)(cp:0<c)
    (gD:IsUnit (G z).det)(bD:IsUnit (B p).det)(sy:(B p).transpose=B p)
    (gQ:0<graphActualClockSquare G φ z)
    (gB:∀a b,chartB G z a b=chartB B p (I a) (I b))
    (cl:∀a,fderiv ℝ t p (I a)=c*fderiv ℝ φ z a):
    0<graphActualClockSquare B t p ∧
    graphActualClockSquare B t p=c^2*graphActualClockSquare G φ z ∧
    ∀n:V₄,-chartB G z n (graphActualTemporalObserver G φ z)=
      -chartB B p (I n) (graphActualTemporalObserver B t p):=by
  let J:=graphActualClockGradient G φ z
  let K:=graphActualClockGradient B t p
  have push:K=c • I J:=by
    apply rest_mass_actual_written_metric_right_slot_nondegenerate B p K (c • I J) bD
    intro w
    obtain ⟨a,rfl⟩:=I.surjective w
    rw [show K=graphActualClockGradient B t p from rfl,actualGraph_clockGradient_written B t p bD,cl,
      map_smul,smul_eq_mul,←gB,show J=graphActualClockGradient G φ z from rfl,actualGraph_clockGradient_written G φ z gD]
  have k:=actualGraph_clockSquare_same_metric B t p bD
  have j:=actualGraph_clockSquare_same_metric G φ z gD
  have bq:graphActualClockSquare B t p=c^2*graphActualClockSquare G φ z:=by
    change chartB B p K K= -graphActualClockSquare B t p at k
    change chartB G z J J= -graphActualClockSquare G φ z at j
    rw [push] at k
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,←gB,j] at k
    linear_combination k
  have pos:0<graphActualClockSquare B t p:=by rw [bq];exact mul_pos (sq_pos_of_pos cp) gQ
  exact ⟨pos,c30rTod5_the_same_measured_affine_time_covector_pays_its_exact_dual_square_when_read_in_the_true_regular_metric_units
    G B φ t z p I c cp gD bD sy gQ pos gB cl⟩

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_same_physical_comparison_clock_supplies_its_positive_regular_dual_square_and_measured_angle_without_a_second_temporality_assumption
