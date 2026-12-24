import integration_tod3.StationaryActualTimeChartBasis
import integration_tod3.SpinActualSpatialPiolaDivergence

/-! A genuine positively directed flow column fixes the quotient
orientation. The time shear in the other columns never enters
the spatial Jacobian determinant. -/
namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryTransform Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section

theorem actualOriginalOrbit_positive_time_column_splits_signed_determinant
    (J : Mat) (a : ℝ) (H : ∀ i : Ix3,J i.succ 0=0) (J₀ : J 0 0=a) :
    J.det=a*(J.submatrix Fin.succ Fin.succ).det := by
  rw [←Matrix.det_transpose J,Matrix.det_succ_row_zero,Fin.sum_univ_succ]
  have Z : ∀ i : Ix3,J.transpose 0 i.succ=0 := fun i=>H i
  simp only [Z,mul_zero,zero_mul,Finset.sum_const_zero,add_zero,Matrix.transpose_apply,J₀,
    Fin.val_zero,pow_zero,one_mul]
  have E : J.transpose.submatrix Fin.succ Fin.succ=(J.submatrix Fin.succ Fin.succ).transpose := rfl
  rw [Fin.succAbove_zero,E,Matrix.det_transpose]

theorem actualOriginalOrbit_positive_ambient_frame_preserves_spatial_orientation
    (J : Mat) (a : ℝ) (A : 0<a) (H : ∀ i : Ix3,J i.succ 0=0) (J₀ : J 0 0=a)
    (Jpos : 0<J.det) : 0<(J.submatrix Fin.succ Fin.succ).det := by
  rw [actualOriginalOrbit_positive_time_column_splits_signed_determinant J a H J₀] at Jpos
  exact (mul_pos_iff.mp Jpos).resolve_right (fun p=>A.not_gt p.1) |>.2

theorem actualOriginalOrbit_written_spatial_transition_positive_from_same_flow_time
    (F : SpaceTimeModel→SpaceTimeModel) (x : SpaceTimeModel)
    (DF : DifferentiableAt ℝ F x) (a : ℝ) (A : 0<a)
    (T : fderiv ℝ F x (eAxis 0)=a • eAxis 0)
    (Jpos : 0<(actualChartJacobian F x).det) :
    0<((actualChartJacobian F x).submatrix Fin.succ Fin.succ).det := by
  have sign0 : actualChartJacobian F x 0 0=a := by
    rw [actual_axis_jacobian F x DF,T]
    simp [eAxis]
  have zero (i : Ix3) : actualChartJacobian F x i.succ 0=0 := by
    rw [actual_axis_jacobian F x DF,T]
    simp [eAxis,Fin.succ_ne_zero i]
  exact actualOriginalOrbit_positive_ambient_frame_preserves_spatial_orientation _ a A zero sign0 Jpos

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualOriginalOrbit_positive_time_column_splits_signed_determinant
#print axioms EMClassification.Tod4.actualOriginalOrbit_positive_ambient_frame_preserves_spatial_orientation
#print axioms EMClassification.Tod4.actualOriginalOrbit_written_spatial_transition_positive_from_same_flow_time
