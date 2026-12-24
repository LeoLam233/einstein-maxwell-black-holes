import integration_tod3.RecoveryRoundHessian
import integration_tod3.SpinActualNativeImprovedConformal
import integration_tod3.SpinActualSpatialChartScalar

/-! C30R (conformal-ricci), the contracted normal-frame exact
difference. This is the four curvature terms of the real
three-dimensional connection, with the true gradient and
Hessian slots as distinct inputs. -/
namespace EMClassification.Tod3.Recovery
open Set Filter Function Tod4 SpinClifford PairedGeometry SpatialChartCovariance
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 16600000

def actualRecoveryConformalNormalDelta (e : Tangent) (i : Ix3) : SpinRealMatrix :=
  fun k j=>e i*(1:SpinRealMatrix) k j+e j*(1:SpinRealMatrix) k i-e k*(1:SpinRealMatrix) i j

theorem actual_normal_conformal_Ricci_difference_expanded
    (e : Tangent) (H : SpinRealMatrix) (a b : Ix3) :
    (∑ k : Ix3,(actualRecoveryConformalNormalDelta (H k) b-
      actualRecoveryConformalNormalDelta (H b) k+
      actualRecoveryConformalNormalDelta e k*actualRecoveryConformalNormalDelta e b-
      actualRecoveryConformalNormalDelta e b*actualRecoveryConformalNormalDelta e k) k a)=
        H a b-2*H b a+e a*e b-
          ((∑ k : Ix3,H k k)+sq3 e)*(1:SpinRealMatrix) a b := by
  fin_cases a <;> fin_cases b <;>
    simp only [actualRecoveryConformalNormalDelta,Matrix.one_apply,Matrix.mul_apply,Matrix.sub_apply,
      Matrix.add_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue,Fin.zero_eta,
      Fin.succ_zero_eq_one,Fin.succ_one_eq_two,add_zero,sq3,dot3] <;>
    norm_num <;> ring

theorem actual_normal_conformal_Ricci_difference_same_symmetric_hessian
    (e : Tangent) (H : SpinRealMatrix) (hs : ∀ i j,H i j=H j i) (a b : Ix3) :
    (∑ k : Ix3,(actualRecoveryConformalNormalDelta (H k) b-
      actualRecoveryConformalNormalDelta (H b) k+
      actualRecoveryConformalNormalDelta e k*actualRecoveryConformalNormalDelta e b-
      actualRecoveryConformalNormalDelta e b*actualRecoveryConformalNormalDelta e k) k a)=
        -H a b+e a*e b-((∑ k : Ix3,H k k)+sq3 e)*(1:SpinRealMatrix) a b := by
  rw [actual_normal_conformal_Ricci_difference_expanded,hs b a]
  ring

def actualRecoveryLogDifferentialAxis (u : SpaceModel→ℝ) (x : SpaceModel) : Tangent :=
  fun i=>normCutSpatialPartial u x i

def actualRecoveryConformalGammaDifference
    (h : SpatialCov2) (u : SpaceModel→ℝ) (i : Ix3) (x : SpaceModel) : SpinRealMatrix :=
  fun k j=>
    actualRecoveryLogDifferentialAxis u x i * (1:SpinRealMatrix) k j +
    actualRecoveryLogDifferentialAxis u x j * (1:SpinRealMatrix) k i -
      ((h x)⁻¹).mulVec (actualRecoveryLogDifferentialAxis u x) k*h x i j

theorem actual_conformal_real_Gamma_difference
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel)
    (ud : DifferentiableAt ℝ u x) (hd : ∀ a b,DifferentiableAt ℝ (fun y=>h y a b) x)
    (sy : ∀ i j,h x i j=h x j i)
    (po : ∀ v : Tangent,v≠0→0<spinPhysicalQuadratic (h x) v) (i : Ix3) :
    actualNativeSpinGamma (nativeSpinConformalMetric h (fun y=>Real.exp (u y))) i x=
      actualNativeSpinGamma h i x+actualRecoveryConformalGammaDifference h u i x := by
  ext k j
  have D := actual_native_spin_conformal_Gamma h (fun y=>Real.exp (u y)) x (Real.exp_pos _)
    ud.exp hd sy po i k j
  dsimp only at D
  rw [actual_native_exp_log_differential u x ud] at D
  change _ = actualNativeSpinGamma h i x k j+
    (actualRecoveryLogDifferentialAxis u x i * (1:SpinRealMatrix) k j +
    actualRecoveryLogDifferentialAxis u x j * (1:SpinRealMatrix) k i -
      ((h x)⁻¹).mulVec (actualRecoveryLogDifferentialAxis u x) k*h x i j)
  unfold actualRecoveryLogDifferentialAxis
  exact D.trans (by ring)

theorem actual_true_conformal_Gamma_difference_at_normal_metric_point
    (h : SpatialCov2) (u : SpaceModel→ℝ) (x : SpaceModel) (hx : h x=1) (i : Ix3) :
    actualRecoveryConformalGammaDifference h u i x=
      actualRecoveryConformalNormalDelta (actualRecoveryLogDifferentialAxis u x) i := by
  unfold actualRecoveryConformalGammaDifference actualRecoveryConformalNormalDelta
  have H : (1:SpinRealMatrix)⁻¹=1 := by
    simpa only [mul_one] using Matrix.nonsing_inv_mul (1:SpinRealMatrix) (by simp)
  rw [hx,H,Matrix.one_mulVec]

#print axioms actual_normal_conformal_Ricci_difference_expanded
#print axioms actual_normal_conformal_Ricci_difference_same_symmetric_hessian
#print axioms actual_conformal_real_Gamma_difference
#print axioms actual_true_conformal_Gamma_difference_at_normal_metric_point
end
end EMClassification.Tod3.Recovery