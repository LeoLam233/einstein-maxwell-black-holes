import TOD2_REALIZATION_KN_S0_ACTUAL_RANK_METRIC_POINT_PULL_R4
import TOD2_REALIZATION_KN_ACTUAL_POSITIVE_ORIENTATION_BOX_R4
import integration_tod3.StationaryActualCoordinateRicci

/-! The exact C30R corotating change is a genuine linear chart
map, not just a pointwise matrix inserted into Ricci. It fixes
the functions r and q on the whole original off-axis open set. -/
namespace EMClassification.KNConverse
open Set Filter Function
open EMClassification.Tod3.StationaryPrimitive EMClassification.Tod3.ChartCovariance
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false
local notation "X" => SpaceTimeModel

def knSeedActualCorotatingChart (a:ℝ) : X→L[ℝ]X :=
  ContinuousLinearMap.id ℝ X-(axisRead 0).smulRight (a • eAxis 3)

theorem kn_sZero_corotating_axis_rq (a:ℝ) (x:X) (i:Ix4) (hi:i≠3) :
    axisRead i (knSeedActualCorotatingChart a x)=axisRead i x := by
  change axisRead i (x-(axisRead 0 x) • (a • eAxis 3))=axisRead i x
  rw [map_sub,map_smul,map_smul]
  have z : axisRead i (eAxis 3)=0 := by simp [axisRead,eAxis,hi]
  rw [z,smul_zero,smul_zero,sub_zero]

theorem kn_sZero_actual_corotating_preserves_full_box (r a:ℝ) :
    MapsTo (knSeedActualCorotatingChart a) (actualKNPositiveOrientationBox r)
      (actualKNPositiveOrientationBox r) := by
  intro x hx
  change r<axisRead 1 (knSeedActualCorotatingChart a x) ∧
    axisRead 2 (knSeedActualCorotatingChart a x)∈Ioo (-1:ℝ) 1
  rw [kn_sZero_corotating_axis_rq a x 1 (by decide),kn_sZero_corotating_axis_rq a x 2 (by decide)]
  exact hx

theorem kn_sZero_actual_corotating_jacobian (a:ℝ) (x:X) :
    actualChartJacobian (knSeedActualCorotatingChart a) x=knSeedCorotatingJacobian a := by
  ext i j
  let f := (axisRead i).comp (knSeedActualCorotatingChart a)
  change fderiv ℝ (f:X→ℝ) x (eAxis j)=_
  rw [f.hasFDerivAt.fderiv]
  change axisRead i (eAxis j-(axisRead 0 (eAxis j)) • (a • eAxis 3))=_
  rw [map_sub,map_smul,map_smul]
  fin_cases i <;> fin_cases j <;>
    simp [axisRead,eAxis,knSeedCorotatingJacobian,smul_eq_mul]

theorem kn_sZero_actual_corotating_jacobian_unit (a:ℝ) (x:X) :
    IsUnit (actualChartJacobian (knSeedActualCorotatingChart a) x).det := by
  rw [kn_sZero_actual_corotating_jacobian,kn_sZero_true_corotating_jacobian_det]
  exact isUnit_one

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_sZero_actual_corotating_preserves_full_box
#print axioms EMClassification.KNConverse.kn_sZero_actual_corotating_jacobian
#print axioms EMClassification.KNConverse.kn_sZero_actual_corotating_jacobian_unit
