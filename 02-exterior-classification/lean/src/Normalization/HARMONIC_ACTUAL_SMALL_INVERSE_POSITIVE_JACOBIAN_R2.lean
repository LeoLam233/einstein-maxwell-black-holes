import TOD2_NORM_HARMONIC_ACTUAL_SHEAR_POSITIVE_ORIENTATION_R4
import integration_tod3.StationaryActualCoordinateJets

/-! The actual inverse Jacobian of the same small four-coordinate
displacement is positive in the chosen physical Cartesian axes. -/
namespace EMClassification
open Set Filter Function
open EMClassification.Tod3.ChartCovariance
open scoped ContDiff Topology NNReal
noncomputable section
set_option autoImplicit false

theorem norm_actual_cartesian_axes_basis (i:Ix4) :
    PiLp.basisFun 2 ℝ Ix4 i=eAxis i := by
  rw [PiLp.basisFun_apply]
  apply PiLp.ext
  intro j
  by_cases J:j=i
  · subst j
    simp [eAxis]
  · simp [eAxis,J]

theorem norm_actual_written_jacobian_is_derivative_matrix
    (F:SpaceTimeModel→SpaceTimeModel) (x:SpaceTimeModel) (H:DifferentiableAt ℝ F x) :
    actualChartJacobian F x =
      LinearMap.toMatrix (PiLp.basisFun 2 ℝ Ix4) (PiLp.basisFun 2 ℝ Ix4) (fderiv ℝ F x).toLinearMap := by
  ext i j
  rw [actual_axis_jacobian F x H,LinearMap.toMatrix_apply,PiLp.basisFun_repr,
    norm_actual_cartesian_axes_basis]
  rfl

theorem norm_actual_same_small_written_inverse_positive_jacobian
    (U J:SpaceTimeModel→SpaceTimeModel) (x:SpaceTimeModel)
    (DU:DifferentiableAt ℝ U (J x)) (DJ:DifferentiableAt ℝ J x)
    (B:‖fderiv ℝ U (J x)‖<1)
    (I:∀y,J y+U (J y)=y) : 0<(actualChartJacobian J x).det := by
  let F:=fun y:SpaceTimeModel=>y+U y
  let b:=PiLp.basisFun 2 ℝ Ix4
  let A:=ContinuousLinearMap.id ℝ SpaceTimeModel+fderiv ℝ U (J x)
  let C:=fderiv ℝ J x
  have FD : HasFDerivAt F A (J x) := (hasFDerivAt_id (𝕜:=ℝ) (J x)).add DU.hasFDerivAt
  have CI : A.comp C=ContinuousLinearMap.id ℝ SpaceTimeModel := by
    have H := FD.comp x DJ.hasFDerivAt
    have E : F ∘ J = id := funext I
    rw [E] at H
    exact H.unique (hasFDerivAt_id (𝕜:=ℝ) x)
  have M : LinearMap.toMatrix b b A.toLinearMap * LinearMap.toMatrix b b C.toLinearMap=1 := by
    rw [←LinearMap.toMatrix_comp]
    change LinearMap.toMatrix b b (A.comp C).toLinearMap=1
    rw [CI]
    exact LinearMap.toMatrix_id b
  have APos : 0<(LinearMap.toMatrix b b A.toLinearMap).det :=
    norm_actual_small_shear_matrix_det_positive b _ B
  have Eq := congrArg Matrix.det M
  rw [Matrix.det_mul,Matrix.det_one] at Eq
  have Pos : 0<(LinearMap.toMatrix b b C.toLinearMap).det := by
    by_contra! N
    have W := mul_nonpos_of_nonneg_of_nonpos APos.le N
    linarith only [W,Eq]
  rw [norm_actual_written_jacobian_is_derivative_matrix J x DJ]
  exact Pos

end
end EMClassification
#print axioms EMClassification.norm_actual_written_jacobian_is_derivative_matrix
#print axioms EMClassification.norm_actual_same_small_written_inverse_positive_jacobian

