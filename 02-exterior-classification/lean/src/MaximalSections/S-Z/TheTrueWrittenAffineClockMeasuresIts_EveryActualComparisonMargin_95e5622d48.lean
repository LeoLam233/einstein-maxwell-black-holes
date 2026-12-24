import C30RTod5TheActualMapBetweenTheSameFiniteScaledAndRegularWritersOwnsItsIsometryAndRegularClockDerivativeR2

namespace EMClassification.Tod4
open Set Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford Tod3.SpinWeak Tod3.StationaryRicci
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false

/-- The observer used in the comparison box raises its own literal
affine time covector. Its positive square is exactly the already
measured true inverse time entry, not an added pressure hypothesis. -/
theorem c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric
    (G:Cov2)(z:SpaceTimeModel):
    graphActualClockSquare G (axisRead 0) z= -((G z)⁻¹) 0 0:=by
  have row(i:Ix4):graphActualClockCovector (axisRead 0) z i=(if i=0 then 1 else 0):=by
    unfold graphActualClockCovector chartPartial
    rw [(axisRead 0).fderiv]
    fin_cases i <;> norm_num [axisRead,eAxis]
  have q(i:Ix4):graphActualClockGradient G (axisRead 0) z i=((G z)⁻¹) i 0:=by
    change (((G z)⁻¹).mulVec (graphActualClockCovector (axisRead 0) z)) i=_
    simp only [Matrix.mulVec,dotProduct,row,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [graphActualClockSquare,row,q,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]

theorem c30rTod5_the_same_true_inverse_and_time_entries_pay_the_literal_comparison_observer_and_vertical_timelikeness
    (G:Cov2)(z:SpaceTimeModel)(m:ℝ)(mp:0<m)
    (cov:((G z)⁻¹) 0 0≤ -m)(ver:G z 0 0≤ -m):
    m≤graphActualClockSquare G (axisRead 0) z ∧ chartB G z (eAxis 0) (eAxis 0)<0:=by
  constructor
  · rw [c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric]
    linarith only [cov]
  · have value:chartB G z (eAxis 0) (eAxis 0)=G z 0 0:=by
      rw [chartB_eval]
      simp [eAxis]
    rw [value]
    exact ver.trans_lt (neg_lt_zero.mpr mp)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_affine_time_covector_has_exactly_the_negative_inverse_time_slot_of_its_written_physical_metric
#print axioms EMClassification.Tod4.c30rTod5_the_same_true_inverse_and_time_entries_pay_the_literal_comparison_observer_and_vertical_timelikeness
