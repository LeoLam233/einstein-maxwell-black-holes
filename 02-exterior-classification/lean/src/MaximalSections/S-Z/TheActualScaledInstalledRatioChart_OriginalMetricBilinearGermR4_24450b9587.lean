import C30RTod5TheActualNormalizedTwoPowerBarriersWithTheirTrueAffineClockGermsPayBothStrictSignsOfTheSameOriginalWrittenHeightsR3
import C30RTod5TheSamePhysicalDoublePaysItsEntireFourDimensionalNativeCocycleAtEveryActualTimeAndOriginalSpatialOverlapR3
import C30RSeatEndsTheSameTrueCorotatingDilatedEventReadsBothOriginalPhysicalFourTensorsByExactlyTheComposedNativeJacobianInsideEveryRealPositiveReceivingRoomR3

namespace EMClassification.Tod4
open Set Filter Function Matrix
open Tod3.StationaryRicci Tod3.StationaryTransform Tod3.RestHarmonic Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff Matrix BigOperators
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 0 in
/-- The true metric scaled by the receiving chart is the exact
bilinear pullback of the original field in its genuine stationary
columns. A unit determinant supplies the actual continuous tangent
isomorphism, without specifying one as a separate datum. -/
theorem c30rTod5_the_unit_actual_scaled_inverse_jacobian_supplies_its_own_four_direction_equivalence_and_literal_full_metric_pullback
    (F:SpaceTimeModel→SpaceTimeModel)(w:SpaceTimeModel)(ε:ℝ)(ep:0<ε)
    (G H:Cov2)
    (smooth:DifferentiableAt ℝ F w)(unit:IsUnit (actualChartJacobian F w).det)
    (model:H w=(ε⁻¹^2) • ((actualChartJacobian F w).transpose*G (F w)*actualChartJacobian F w)):
    (∃L:SpaceTimeModel≃L[ℝ]SpaceTimeModel,L.toContinuousLinearMap=fderiv ℝ F w) ∧
    ∀u v,chartB G (F w) (fderiv ℝ F w u) (fderiv ℝ F w v)=ε^2*chartB H w u v:=by
  let A:=fderiv ℝ F w
  let J:=actualChartJacobian F w
  have Jm:fluxTransferMatrix A=J:=by
    ext i j
    rw [fluxTransferMatrix_apply]
    exact (EMClassification.Tod3.ChartCovariance.actual_axis_jacobian F w smooth i j).symm
  have columns(v:SpaceTimeModel)(i:Ix4):J.mulVec (fun j=>v j) i=A v i:=by
    rw [←Jm]
    symm
    change (axisRead i) (A v)=_
    conv_lhs => rw [←sum_smul_eAxis v,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul,Matrix.mulVec,dotProduct,fluxTransferMatrix_apply,mul_comm]
    rfl
  have inj:Function.Injective A:=by
    intro u v h
    have Jcol:J.mulVec (fun i=>u i)=J.mulVec (fun i=>v i):=by
      funext i
      rw [columns,columns,h]
    have c:=congrArg (fun v:Ix4→ℝ=>J⁻¹.mulVec v) Jcol
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul J unit,
      Matrix.one_mulVec,Matrix.one_mulVec] at c
    ext i
    exact congrFun c i
  let L:SpaceTimeModel≃L[ℝ]SpaceTimeModel:=
    (LinearEquiv.ofBijective A.toLinearMap ⟨inj,(LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mp inj⟩).toContinuousLinearEquiv
  refine ⟨⟨L,rfl⟩,?_⟩
  intro u v
  have pt (i j:Ix4):
      chartB G (F w) (A (eAxis i)) (A (eAxis j))=ε^2*H w i j:=by
    rw [←fluxTransferMatrix_pair G (F w) A, Jm, model, Matrix.smul_apply,smul_eq_mul]
    field_simp [ep.ne'] <;> rfl
  have P (i j:Ix4):
      chartB G (F w) (fderiv ℝ F w (eAxis i)) (fderiv ℝ F w (eAxis j))=ε^2*H w i j:=pt i j
  rw [←sum_smul_eAxis u,←sum_smul_eAxis v]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,chartB_axes,smul_eq_mul,P]
  calc
    _=(∑m:Ix4,∑j:Ix4,ε^2*(v m*(u j*H w j m))):=by
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _=_:=by
      simp only [←Finset.mul_sum]

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_unit_actual_scaled_inverse_jacobian_supplies_its_own_four_direction_equivalence_and_literal_full_metric_pullback
