import integration_tod3.RecoveryActualElectricLengthHessianSameField
import integration_tod3.RecoveryActualRoundConeCenter

/-! The Bochner/static Einstein equations annihilate the genuine Hessian.
Here its *full* raising, not only the traced divergence, is the covariant
derivative of the physical electric gradient. This supplies the Euler
field used to locate the center of the same flat developing map. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance Tod4
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5400000

theorem kn_actual_original_raised_log_gradient_covariant_derivative_is_the_full_raised_Hessian
    (Ω:Set SpaceModel) (O:IsOpen Ω) (h:SpatialCov2) (u:SpaceModel→ℝ)
    (H:∀a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U:ContDiffOn ℝ ∞ u Ω)
    (sy:∀y∈Ω,∀a b,h y a b=h y b a)
    (po:∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x:SpaceModel) (hx:x∈Ω) (i k:Ix3):
    actualRecoveryWrittenCovariant h (actualRecoveryGradient h u) x i k=
      ∑j:Ix3,((h x)⁻¹) k j*actualRecoveryCovariantHessian h u x i j := by
  let K:=fun y=>(h y)⁻¹
  let p:=actualRecoveryLogDifferentialAxis u
  let Γ:=actualNativeSpinGamma h i x
  let W:=actualRecoveryGradient h u
  let q:=fun j=>normCutSpatialPartial (fun y=>p y j) x i
  have kd (a b:Ix3):DifferentiableAt ℝ (fun y=>K y a b) x:=
    ((actual_native_spin_inverse_h_smooth Ω h H sy po a b).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have pd (a:Ix3):DifferentiableAt ℝ (fun y=>p y a) x:=
    ((actual_normCutSpatialPartial_smoothCoefficients u Ω O U a).contDiffAt (O.mem_nhds hx)).differentiableAt (by simp)
  have w (y:SpaceModel) (a:Ix3):W y a=∑j:Ix3,K y a j*p y j:=rfl
  have J (j:Ix3):normCutSpatialPartial (fun y=>K y k j) x i=
      -(Γ*K x) k j-(K x*Γ.transpose) k j:=
    congrArg (fun T:SpinRealMatrix=>T k j) (actual_native_local_inverse_metric_compatibility Ω O h H sy po x hx i)
  have d:normCutSpatialPartial (fun y=>W y k) x i=
      ∑j:Ix3,((-(Γ*K x) k j-(K x*Γ.transpose) k j)*p x j+K x k j*q j):=by
    let b:=fun j:Ix3=>fun y=>K y k j*p y j
    rw [show (fun y=>W y k)=(fun y=>∑j:Ix3,b j y) from funext (fun y=>w y k)]
    have bd (j:Ix3):DifferentiableAt ℝ (b j) x:=(kd k j).mul (pd j)
    rw [actual_partial_fun_sum b x i bd]
    apply Finset.sum_congr rfl
    intro j _
    change normCutSpatialPartial (fun y=>K y k j*p y j) x i=_
    rw [actual_written_partial_mul _ _ x i (kd k j) (pd j),J]
  change normCutSpatialPartial (fun y=>W y k) x i+∑t:Ix3,Γ k t*W x t=
    ∑j:Ix3,K x k j*(q j-∑t:Ix3,Γ t j*p x t)
  rw [d]
  simp_rw [w,Matrix.mul_apply,Matrix.transpose_apply]
  simp only [Fin.sum_univ_three]
  ring

theorem kn_actual_vanishing_same_written_Hessian_makes_the_genuine_electric_gradient_parallel
    (Ω:Set SpaceModel) (O:IsOpen Ω) (h:SpatialCov2) (u:SpaceModel→ℝ)
    (H:∀a b,ContDiffOn ℝ ∞ (fun y=>h y a b) Ω) (U:ContDiffOn ℝ ∞ u Ω)
    (sy:∀y∈Ω,∀a b,h y a b=h y b a) (po:∀y∈Ω,∀v:Tangent,v≠0→0<spinPhysicalQuadratic (h y) v)
    (x:SpaceModel) (hx:x∈Ω) (z:actualRecoveryCovariantHessian h u x=0):
    ∀i k,actualRecoveryWrittenCovariant h (actualRecoveryGradient h u) x i k=0 := by
  intro i k
  rw [kn_actual_original_raised_log_gradient_covariant_derivative_is_the_full_raised_Hessian Ω O h u H U sy po x hx i k,z]
  simp

end
end EMClassification.Tod3.Recovery
#print axioms EMClassification.Tod3.Recovery.kn_actual_vanishing_same_written_Hessian_makes_the_genuine_electric_gradient_parallel
