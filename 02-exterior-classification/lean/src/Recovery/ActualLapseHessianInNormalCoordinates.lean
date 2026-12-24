import integration_tod3.RecoveryActualNormalConformalRicciFromSameFlat
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! The original two equations dN=p du and dp=N du
differentiate on the same true stationary slice, with no new
lapse or independent Hessian being selected. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000

def actualRecoveryCovariantHessian (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel) :
    SpinRealMatrix :=
  fun i j=>actualRecoveryHessianAxes u x i j-
    ∑ k : Ix3,actualNativeSpinGamma h i x k j*actualRecoveryLogDifferentialAxis u x k

theorem actual_original_covariant_hessian_same_normal
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0) :
    actualRecoveryCovariantHessian h u x=actualRecoveryHessianAxes u x := by
  ext i j
  simp only [actualRecoveryCovariantHessian,actual_native_h_connection_at_normal_jet_zero h x h0,
    Matrix.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero]

theorem actual_same_lapse_Hessian_from_log_potential_on_normal_chart
    (h : SpatialCov2) (p N u : SpaceModel→ℝ) (x : SpaceModel)
    (h0 : ∀ d a b,normCutSpatialPartial (fun y=>h y a b) x d=0)
    (pd : DifferentiableAt ℝ p x) (ud : ContDiffAt ℝ 2 u x)
    (nP : ∀ᶠ y in 𝓝 x,∀ j,actualRecoveryLogDifferentialAxis N y j=
      p y*actualRecoveryLogDifferentialAxis u y j)
    (pN : ∀ i,actualRecoveryLogDifferentialAxis p x i=N x*actualRecoveryLogDifferentialAxis u x i)
    (i j : Ix3) :
    actualRecoveryCovariantHessian h N x i j=
      p x*actualRecoveryCovariantHessian h u x i j+
        N x*actualRecoveryLogDifferentialAxis u x i*actualRecoveryLogDifferentialAxis u x j := by
  rw [actual_original_covariant_hessian_same_normal h N x h0,
      actual_original_covariant_hessian_same_normal h u x h0]
  have G : (fun y=>actualRecoveryLogDifferentialAxis N y j)=ᶠ[𝓝 x]
      (fun y=>p y*actualRecoveryLogDifferentialAxis u y j) :=
    nP.mono fun y Y=>Y j
  have d := congrArg (fun v : SpaceModel→L[ℝ]ℝ=>v (endUnitAxis i)) G.fderiv_eq
  change normCutSpatialPartial (fun y=>actualRecoveryLogDifferentialAxis N y j) x i=
    normCutSpatialPartial (fun y=>p y*actualRecoveryLogDifferentialAxis u y j) x i at d
  change normCutSpatialPartial (fun y=>actualRecoveryLogDifferentialAxis N y j) x i=_
  rw [d,actual_written_partial_mul p (fun y=>actualRecoveryLogDifferentialAxis u y j) x i pd
    (actual_normCutSpatialPartial_of_C2 u x ud j)]
  change (actualRecoveryLogDifferentialAxis p x i)*actualRecoveryLogDifferentialAxis u x j+
    p x*actualRecoveryHessianAxes u x i j=_
  rw [pN i,add_comm]

theorem actual_lapse_square_log_slot_reads_same_rate (N : SpaceModel→ℝ)
    (x : SpaceModel) (N0 : N x≠0) (nd : DifferentiableAt ℝ N x) (i : Ix3) :
    actualRecoveryLogDifferentialAxis (fun y=>N y^2) x i/(2*N x^2)=
      actualRecoveryLogDifferentialAxis N x i/N x := by
  change normCutSpatialPartial (fun y=>N y^2) x i/(2*N x^2)=normCutSpatialPartial N x i/N x
  simp only [pow_two]
  rw [actual_written_partial_mul N N x i nd nd]
  field_simp [N0]
  ring

theorem actual_lapse_normal_Ricci_time_line_price
    (N : SpaceModel→ℝ) (x : SpaceModel) (D : ContDiffAt ℝ 2 N x) (N0 : N x≠0) (i j : Ix3) :
    normCutSpatialPartial (fun y=>actualRecoveryLogDifferentialAxis N y i/N y) x j+
      (actualRecoveryLogDifferentialAxis N x i/N x)*(actualRecoveryLogDifferentialAxis N x j/N x)=
      actualRecoveryHessianAxes N x i j/N x := by
  let w := fun y=>actualRecoveryLogDifferentialAxis N y i
  have wd : DifferentiableAt ℝ w x := actual_normCutSpatialPartial_of_C2 N x D i
  have nd : DifferentiableAt ℝ N x := D.differentiableAt (by simp)
  have inv := (hasDerivAt_inv N0).comp_hasFDerivAt x nd.hasFDerivAt
  have d := (wd.hasFDerivAt.mul inv).fderiv
  change fderiv ℝ (fun y=>w y*(N y)⁻¹) x=_ at d
  have E : normCutSpatialPartial (fun y=>w y/N y) x j=
      (normCutSpatialPartial w x j*N x-w x*actualRecoveryLogDifferentialAxis N x j)/(N x)^2 := by
    unfold normCutSpatialPartial
    simp_rw [div_eq_mul_inv]
    rw [d]
    simp only [_root_.add_apply,_root_.smul_apply,smul_eq_mul,Function.comp_apply]
    unfold actualRecoveryLogDifferentialAxis normCutSpatialPartial
    field_simp [N0]
    ring
  change normCutSpatialPartial (fun y=>w y/N y) x j+_ =_
  rw [E,show normCutSpatialPartial w x j=actualRecoveryHessianAxes N x i j from
    actual_scalarChartPartial_second_symm N x D j i]
  field_simp [N0]
  ring

#print axioms actual_original_covariant_hessian_same_normal
#print axioms actual_same_lapse_Hessian_from_log_potential_on_normal_chart
#print axioms actual_lapse_square_log_slot_reads_same_rate
#print axioms actual_lapse_normal_Ricci_time_line_price
end
end EMClassification.Tod3.Recovery