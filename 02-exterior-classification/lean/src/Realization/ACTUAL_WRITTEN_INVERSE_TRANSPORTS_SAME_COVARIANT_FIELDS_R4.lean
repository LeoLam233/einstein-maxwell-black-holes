import TOD2_REALIZATION_ACTUAL_ELECTROVAC_ANY_SIGN_WRITTEN_COVARIANCE
import GEODESIC_ACTUAL_STATIONARY_ACCELERATION_R4

/-! Compare actual pulled tensors without assuming a formal
matrix chart. In particular an exact inverse germ gives back
both original tensor fields in the true physical chart. -/
namespace EMClassification.Tod3.ChartCovariance
open Set Filter Function Matrix
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
local notation "E" => SpaceTimeModel

theorem actual_coordinate_pull_reads_same_true_bilinear
    (f:E→E) (g:Cov2) (x:E) (D:DifferentiableAt ℝ f x) (u v:E) :
    chartB (actualCoordinatePull f g) x u v=
      chartB g (f x) (fderiv ℝ f x u) (fderiv ℝ f x v) := by
  let A:=fderiv ℝ f x
  let J:=actualChartJacobian f x
  have axes (i j:Ix4) :
      chartB (actualCoordinatePull f g) x (eAxis i) (eAxis j)=
      chartB g (f x) (A (eAxis i)) (A (eAxis j)) := by
    rw [chartB_axes,chartB_eval]
    change (J.transpose*g (f x)*J) i j=_
    simp [Matrix.mul_apply,Matrix.transpose_apply,J,actual_axis_jacobian f x D,
      Fin.sum_univ_four,A]
    ring
  let B₀:=chartB (actualCoordinatePull f g) x
  let B₁:=chartB g (f x)
  change B₀ u v=B₁ (A u) (A v)
  conv =>
    lhs
    rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  conv =>
    rhs
    rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,B₀,B₁,axes]

theorem actual_injective_true_derivative_has_nonzero_coordinate_Jacobian
    (f:E→E) (x:E) (D:DifferentiableAt ℝ f x)
    (I:Injective (fderiv ℝ f x)) : (actualChartJacobian f x).det≠0 := by
  let J:=actualChartJacobian f x
  let A:=fderiv ℝ f x
  let a:=fun z:Ix4→ℝ=>WithLp.toLp 2 z
  have R (z:Ix4→ℝ) : J *ᵥ z=fun i=>(A (a z)) i := by
    funext i
    conv_rhs => rw [←sum_smul_eAxis (a z)]
    simp [Matrix.mulVec,dotProduct,actual_axis_jacobian f x D,J,A,a,smul_eq_mul,map_sum,map_smul,mul_comm]
  have H : Injective J.mulVec := by
    intro u v H
    change J *ᵥ u=J *ᵥ v at H
    rw [R,R] at H
    have hE : A (a u)=A (a v) := PiLp.ext (congrFun H)
    exact congrArg (WithLp.ofLp (p:=2)) (I hE)
  exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det J).mp
    (Matrix.mulVec_injective_iff_isUnit.mp H))

theorem actual_written_inverse_germ_returns_same_covariant_fields
    (f e:E→E) (g G:Cov2) (x:E)
    (D:DifferentiableAt ℝ e x) (F:DifferentiableAt ℝ f (e x))
    (L:(f∘e)=ᶠ[𝓝 x]id) (hG:G (e x)=actualCoordinatePull f g (e x)) :
    actualCoordinatePull e G x=g x ∧ (actualChartJacobian e x).det≠0 := by
  have ex : f (e x)=x:=L.self_of_nhds
  have J : (fderiv ℝ f (e x)).comp (fderiv ℝ e x)=ContinuousLinearMap.id ℝ E :=
    (((F.hasFDerivAt.comp x D.hasFDerivAt).congr_of_eventuallyEq L.symm).fderiv).symm.trans
      (hasFDerivAt_id x).fderiv
  have A (u:E) : fderiv ℝ f (e x) (fderiv ℝ e x u)=u :=
    congrArg (fun K:E→L[ℝ]E=>K u) J
  have Z (u v:E) : chartB G (e x) u v=chartB (actualCoordinatePull f g) (e x) u v := by
    simp only [chartB,hG]
  constructor
  · ext i j
    have h := actual_coordinate_pull_reads_same_true_bilinear e G x D (eAxis i) (eAxis j)
    rw [chartB_axes,Z,actual_coordinate_pull_reads_same_true_bilinear f g (e x) F,ex,A,A,chartB_axes] at h
    exact h
  · apply actual_injective_true_derivative_has_nonzero_coordinate_Jacobian e x D
    intro u v h
    exact (A u).symm.trans ((congrArg (fderiv ℝ f (e x)) h).trans (A v))

end
end EMClassification.Tod3.ChartCovariance
#print axioms EMClassification.Tod3.ChartCovariance.actual_coordinate_pull_reads_same_true_bilinear
#print axioms EMClassification.Tod3.ChartCovariance.actual_injective_true_derivative_has_nonzero_coordinate_Jacobian
#print axioms EMClassification.Tod3.ChartCovariance.actual_written_inverse_germ_returns_same_covariant_fields
