import integration_tod3.RecoveryActualOriginalHarmonicHessianCovariance
import integration_tod3.RecoveryActualElectricLengthHessianSameField

/-! The electric length is the norm of the actual gradient
of the same scalar: transport through an arbitrary genuine
chart without freezing or reselecting its spatial frame. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 13500000

def actualRecoveryRankOneCovector (e : Tangent) : SpinRealMatrix := fun i j=>e i*e j

theorem actual_recovery_rank_one_covector_natural (J : SpinRealMatrix) (e : Tangent) :
    actualRecoveryRankOneCovector (J.transpose.mulVec e)=J.transpose*actualRecoveryRankOneCovector e*J := by
  ext i j
  change J.transpose.mulVec e i*J.transpose.mulVec e j=(J.transpose*actualRecoveryRankOneCovector e*J) i j
  simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.mul_apply,actualRecoveryRankOneCovector]
  have f1 : Fin.succ (0:Fin 2)=(1:Fin 3) := rfl
  have f2 : (Fin.succ (0:Fin 1)).succ=(2:Fin 3) := rfl
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,f1,f2,add_zero]
  ring

theorem actual_recovery_electric_norm_reads_same_inverse_trace
    (g : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel) :
    actualRecoveryElectricNormSquared g u x=Matrix.trace ((g x)⁻¹*
      actualRecoveryRankOneCovector (actualRecoveryLogDifferentialAxis u x)) := by
  unfold actualRecoveryElectricNormSquared Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,actualRecoveryRankOneCovector]
  apply Finset.sum_congr rfl
  intro a _
  exact Finset.sum_congr rfl fun b _=>by rw [mul_comm (actualRecoveryLogDifferentialAxis u x a)]

theorem actual_recovery_same_electric_length_nonlinear_pull
    (g : SpatialCov2) (f : SpaceModel→SpaceModel) (u : SpaceModel→ℝ) (x : SpaceModel)
    (fD : DifferentiableAt ℝ f x) (uD : DifferentiableAt ℝ u (f x))
    (hJ : IsUnit (actualChartJacobian f x).det) (hG : IsUnit (g (f x)).det) :
    actualRecoveryElectricNormSquared (actualCoordinatePull f g) (u∘f) x=
      actualRecoveryElectricNormSquared g u (f x) := by
  let J := actualChartJacobian f x
  let e := actualRecoveryLogDifferentialAxis u (f x)
  have R : actualRecoveryLogDifferentialAxis (u∘f) x=J.transpose.mulVec e := by
    funext i
    change normCutSpatialPartial (fun y=>u (f y)) x i=∑ j,J j i*e j
    exact actual_scalarChartPartial_comp f u x i fD uD
  rw [actual_recovery_electric_norm_reads_same_inverse_trace,
    actual_recovery_electric_norm_reads_same_inverse_trace g u (f x),R,
    actual_recovery_rank_one_covector_natural]
  exact actual_spatial_ricci_scalar_contraction_of_metric_pull (g (f x)) J _ hJ hG

#print axioms actual_recovery_rank_one_covector_natural
#print axioms actual_recovery_electric_norm_reads_same_inverse_trace
#print axioms actual_recovery_same_electric_length_nonlinear_pull
end
end EMClassification.Tod3.Recovery