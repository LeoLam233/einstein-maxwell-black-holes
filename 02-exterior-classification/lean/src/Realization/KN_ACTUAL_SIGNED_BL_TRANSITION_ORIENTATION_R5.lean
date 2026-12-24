import TOD2_REALIZATION_KN_ACTUAL_SIGNED_BL_TRANSITION_R3

/-! Real Jacobian orientation of the original signed BL↔collar
change. The same determinant +1 permits transporting the actual
Hodge Maxwell field, including on the extremal overlap. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.ChartCovariance
open scoped BigOperators
noncomputable section
set_option autoImplicit false

theorem kn_original_radial_time_azimuth_shear_matrix_det (a b:ℝ) :
    (!![1,a,0,0;0,1,0,0;0,0,1,0;0,b,0,1] : Matrix Ix4 Ix4 ℝ).det=1 := by
  let U : Matrix Ix4 Ix4 ℝ := 1
  let B := U.updateRow 0 (U 0 + a • U 1)
  let C := B.updateRow 3 (B 3 + b • B 1)
  have E : (!![1,a,0,0;0,1,0,0;0,0,1,0;0,b,0,1] : Matrix Ix4 Ix4 ℝ)=C := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [U,B,C,Matrix.updateRow_apply,Matrix.one_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [E,show C.det=B.det from Matrix.det_updateRow_add_smul_self B (by decide : (3:Ix4)≠1) b,
    show B.det=U.det from Matrix.det_updateRow_add_smul_self U (by decide : (0:Ix4)≠1) a]
  exact Matrix.det_one

theorem kn_actual_signed_BL_transition_determinant_one
    (P:Parameters) (s:ℝ) (x:SpaceTimeModel) (hx:outer P<axisRead 1 x) :
    (actualChartJacobian (originalKNSignedToBL P s) x).det=1 := by
  let a := -(s*(radialA P (axisRead 1 x)/radialDelta P (axisRead 1 x)))
  let b := -(s*(P.spin/radialDelta P (axisRead 1 x)))
  have T : actualChartJacobian (originalKNSignedToBL P s) x=
      !![1,a,0,0;0,1,0,0;0,0,1,0;0,b,0,1] := by
    ext i j
    rw [kn_actual_signed_to_BL_chart_jacobian P s x hx]
    fin_cases i <;> fin_cases j <;> simp [a,b]
  rw [T,kn_original_radial_time_azimuth_shear_matrix_det]

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_signed_BL_transition_determinant_one
