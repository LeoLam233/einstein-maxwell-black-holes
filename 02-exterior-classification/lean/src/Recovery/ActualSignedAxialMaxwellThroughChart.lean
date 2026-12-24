import integration_tod3.RecoveryActualAxialOriginalElectricTangency
import integration_tod3.RecoveryActualElectricNormTrueChart
import integration_tod3.SpinActualSpatialPhysicalDivergence

/-! Signed physical Maxwell row through an arbitrary nonlinear
spatial rechart. Its Jacobian sign is computed from the chart and is
constant near the point. Both the axial vector and raised electric
field are from the same pulled physical metric. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000

theorem actual_recovery_cross_two_vectors_oriented_chart (J : SpinRealMatrix)
    (a b : Tangent) : J.transpose.mulVec (cross3 (J.mulVec a) (J.mulVec b))=J.det • cross3 a b := by
  funext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,cross3,Matrix.det_fin_three] <;> ring

theorem actual_recovery_raised_physical_covector_chart (h J : SpinRealMatrix)
    (j : IsUnit J.det) (u : IsUnit h.det) (p : Tangent) :
    (J.transpose*h*J)⁻¹.mulVec (J.transpose.mulVec p)=J⁻¹.mulVec (h⁻¹.mulVec p) := by
  let Q := J.transpose*h*J
  have q : IsUnit Q.det := by unfold Q; rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose]; exact (j.mul u).mul j
  have e : Q.mulVec (J⁻¹.mulVec (h⁻¹.mulVec p))=J.transpose.mulVec p := by
    simp only [Matrix.mulVec_mulVec]
    congr 1
    unfold Q
    simp only [mul_assoc,←mul_assoc J J⁻¹,Matrix.mul_nonsing_inv J j,one_mul,Matrix.mul_nonsing_inv h u,mul_one]
  change Q⁻¹.mulVec (J.transpose.mulVec p)=_
  rw [←e,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ q,Matrix.one_mulVec]

theorem actual_recovery_scalar_differential_through_same_chart
    (f : SpaceModel→SpaceModel) (u : SpaceModel→ℝ) (x : SpaceModel)
    (df : DifferentiableAt ℝ f x) (du : DifferentiableAt ℝ u (f x)) :
    actualRecoveryLogDifferentialAxis (u∘f) x=(actualChartJacobian f x).transpose.mulVec (actualRecoveryLogDifferentialAxis u (f x)) := by
  funext i
  exact actual_scalarChartPartial_comp f u x i df du

theorem actual_recovery_physical_density_through_same_jacobian
    (h : SpinRealMatrix) (J : SpinRealMatrix) :
    Real.sqrt (J.transpose*h*J).det=|J.det| *Real.sqrt h.det := by
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,
    show J.det*h.det*J.det=J.det^2*h.det from by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem actual_recovery_axial_Maxwell_signed_covector_pulls_at_point
    (h : SpatialCov2) (f : SpaceModel→SpaceModel) (u b : SpaceModel→ℝ)
    (p : SpaceModel→Tangent) (x : SpaceModel) (σ s : ℝ)
    (df : DifferentiableAt ℝ f x) (du : DifferentiableAt ℝ u (f x)) (db : DifferentiableAt ℝ b (f x))
    (j : IsUnit (actualChartJacobian f x).det)
    (sign : (actualChartJacobian f x).det=s*|(actualChartJacobian f x).det|)
    (unit : IsUnit (h (f x)).det)
    (row : actualRecoveryLogDifferentialAxis b (f x)=(σ*actualHorizontalChartDensity h (f x)) •
      cross3 (actualRecoveryGradient h u (f x)) (actualNativeRaiseCovector h p (f x))) :
    actualRecoveryLogDifferentialAxis (b∘f) x=((σ*s)*actualHorizontalChartDensity (actualCoordinatePull f h) x) •
      cross3 (actualRecoveryGradient (actualCoordinatePull f h) (u∘f) x)
        (actualNativeRaiseCovector (actualCoordinatePull f h) (actualRecoveryCovectorPull f p) x) := by
  let J := actualChartJacobian f x
  let g := h (f x)
  let V := actualRecoveryGradient h u (f x)
  let X := actualNativeRaiseCovector h p (f x)
  let V' := J⁻¹.mulVec V
  let X' := J⁻¹.mulVec X
  have v : J.mulVec V'=V := by unfold V'; rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ j,Matrix.one_mulVec]
  have z : J.mulVec X'=X := by unfold X'; rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ j,Matrix.one_mulVec]
  have d := actual_recovery_cross_two_vectors_oriented_chart J V' X'
  rw [v,z] at d
  have ve : actualRecoveryGradient (actualCoordinatePull f h) (u∘f) x=V' := by
    change (J.transpose*g*J)⁻¹.mulVec (actualRecoveryLogDifferentialAxis (u∘f) x)=_
    rw [actual_recovery_scalar_differential_through_same_chart f u x df du]
    exact actual_recovery_raised_physical_covector_chart g J j unit _
  have xe : actualNativeRaiseCovector (actualCoordinatePull f h) (actualRecoveryCovectorPull f p) x=X' :=
    actual_recovery_raised_physical_covector_chart g J j unit _
  have rho : actualHorizontalChartDensity (actualCoordinatePull f h) x=|J.det| *actualHorizontalChartDensity h (f x) :=
    actual_recovery_physical_density_through_same_jacobian g J
  rw [actual_recovery_scalar_differential_through_same_chart f b x df db,row,Matrix.mulVec_smul,ve,xe,rho]
  change (σ*actualHorizontalChartDensity h (f x)) • J.transpose.mulVec (cross3 V X)=_
  rw [d,smul_smul]
  congr 1
  change J.det=s*|J.det| at sign
  calc _=σ*actualHorizontalChartDensity h (f x)*(s*|J.det|) := congrArg (fun a=>σ*actualHorizontalChartDensity h (f x)*a) sign
       _=_ := by ring

theorem actual_recovery_axial_scalar_reads_identically_after_rechart
    (h : SpatialCov2) (f : SpaceModel→SpaceModel) (u : SpaceModel→ℝ) (p : SpaceModel→Tangent)
    (x : SpaceModel) (df : DifferentiableAt ℝ f x) (du : DifferentiableAt ℝ u (f x))
    (j : IsUnit (actualChartJacobian f x).det) (unit : IsUnit (h (f x)).det) :
    actualRecoveryAxialElectricRead (u∘f) (actualNativeRaiseCovector (actualCoordinatePull f h)
      (actualRecoveryCovectorPull f p)) x=actualRecoveryAxialElectricRead u (actualNativeRaiseCovector h p) (f x) := by
  let J := actualChartJacobian f x
  let x₁ := actualNativeRaiseCovector h p (f x)
  let e := actualRecoveryLogDifferentialAxis u (f x)
  have pair (a b : Tangent) : dot3 (J.transpose.mulVec a) b=dot3 a (J.mulVec b) := by
    simp only [dot3,Matrix.mulVec,dotProduct,Fin.sum_univ_three,Matrix.transpose_apply]
    ring
  have R : actualNativeRaiseCovector (actualCoordinatePull f h) (actualRecoveryCovectorPull f p) x=J⁻¹.mulVec x₁ :=
    actual_recovery_raised_physical_covector_chart (h (f x)) J j unit _
  unfold actualRecoveryAxialElectricRead
  rw [actual_recovery_scalar_differential_through_same_chart f u x df du,R]
  change dot3 (J.transpose.mulVec e) (J⁻¹.mulVec x₁)=dot3 e x₁
  rw [pair,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ j,Matrix.one_mulVec]

#print axioms actual_recovery_cross_two_vectors_oriented_chart
#print axioms actual_recovery_raised_physical_covector_chart
#print axioms actual_recovery_physical_density_through_same_jacobian
#print axioms actual_recovery_axial_Maxwell_signed_covector_pulls_at_point
#print axioms actual_recovery_axial_scalar_reads_identically_after_rechart
end
end EMClassification.Tod3.Recovery
