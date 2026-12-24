import integration_tod3.RecoveryActualCanonicalNativeStaticGaugeReadsItsCovariantShiftDirectlyFromTheOldMetric

/-! The prescribed primitive depends on the chosen geometric section,
not on an arbitrarily chosen horizontal coordinate frame. In a chart
with a tilted clock, the same physical primitive uses the pull of the
original clock. Re-setting its time component in each chart instead
would add a nonzero explicit shear term. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 RestHarmonic StationaryRicci StationaryTransform ChartCovariance
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000

def knActualPrimitiveOfSameSectionClock (g:FourMatrix) (D:ℝ) (τ:StationaryTransform.V4):StationaryTransform.V4:=
  fun i=> -(D/(1+g 0 0))*g 0 i+(1-D/(1+g 0 0))*τ i

theorem kn_actual_the_native_gauge_in_an_adapted_section_equals_the_invariant_expression_with_its_own_clock
    (g:Cov2) (D:SpaceTimeModel→ℝ) (x:SpaceTimeModel) (safe:1+g x 0 0≠0):
    actualRecoveryNativeGaugeFromOldMetric g D x=knActualPrimitiveOfSameSectionClock (g x) (D x) stationTime := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · change 1-D x= -(D x/(1+g x 0 0))*g x 0 0+(1-D x/(1+g x 0 0))*1
    field_simp
    ring
  · simp [actualRecoveryNativeGaugeFromOldMetric,knActualPrimitiveOfSameSectionClock,stationTime,Fin.succ_ne_zero]

theorem kn_actual_any_true_stationary_coordinate_change_transports_the_same_physical_clock_gauge_even_with_a_time_shear
    (g J:FourMatrix) (D:ℝ) (τ:StationaryTransform.V4) (time:∀i,J i 0=stationTime i):
    knActualPrimitiveOfSameSectionClock (J.transpose*g*J) D (J.transpose *ᵥ τ)=
      J.transpose *ᵥ knActualPrimitiveOfSameSectionClock g D τ := by
  have first (i:Ix4):(J.transpose*g) 0 i=g 0 i:=by
    simp [Matrix.mul_apply,Matrix.transpose_apply,time,stationTime]
  have row (i:Ix4):(J.transpose*g*J) 0 i=∑a:Ix4,g 0 a*J a i:=by
    simp only [Matrix.mul_apply,first]
  have norm:(J.transpose*g*J) 0 0=g 0 0:=by
    rw [row]
    simp [time,stationTime]
  funext i
  simp only [knActualPrimitiveOfSameSectionClock,norm,row,Matrix.mulVec,dotProduct,Matrix.transpose_apply,
    Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring

theorem kn_actual_replacing_the_true_section_clock_by_a_fresh_coordinate_clock_has_a_computable_nonzero_in_general_shear_term
    (g J:FourMatrix) (D:ℝ) (time:∀i,J i 0=stationTime i) (i:Ix4):
    let G:=J.transpose*g*J
    let oldClock:=J.transpose *ᵥ stationTime
    knActualPrimitiveOfSameSectionClock G D stationTime i-(J.transpose *ᵥ knActualPrimitiveOfSameSectionClock g D stationTime) i=
      (1-D/(1+G 0 0))*(stationTime i-oldClock i) := by
  intro G oldClock
  rw [←kn_actual_any_true_stationary_coordinate_change_transports_the_same_physical_clock_gauge_even_with_a_time_shear g J D stationTime time]
  change (-(D/(1+G 0 0))*G 0 i+(1-D/(1+G 0 0))*stationTime i)-
    (-(D/(1+G 0 0))*G 0 i+(1-D/(1+G 0 0))*oldClock i)=_
  ring

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_any_true_stationary_coordinate_change_transports_the_same_physical_clock_gauge_even_with_a_time_shear
#print axioms EMClassification.Tod3.Recovery.kn_actual_replacing_the_true_section_clock_by_a_fresh_coordinate_clock_has_a_computable_nonzero_in_general_shear_term
