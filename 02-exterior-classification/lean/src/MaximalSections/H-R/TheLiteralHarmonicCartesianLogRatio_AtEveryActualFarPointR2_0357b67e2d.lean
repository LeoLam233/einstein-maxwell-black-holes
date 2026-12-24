import C30RTod5TheSameSignedPositiveRindlerWriterItselfPaysTheTrueRectangularWeightedAngleReserveOnItsLiteralPhysicalNormalAndAngularBlowupR2
import C30RTod5TheTruePositiveRadialAndAngularComparisonBoxUsesOnlyTheSameOldHeightOnItsCompactPhysicalDomainR4
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace EMClassification.Tod4
open Set Filter Function Matrix ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

local notation "E" => SpaceTimeModel
local notation "Mat" => Matrix Ix4 Ix4 ℝ

def c30rTod5HarmonicLogRatioShape (q:E):E :=
  (axisRead 0 q) • eAxis 0+
    Real.log (axisRead 1 q) • eAxis 1+(axisRead 2 q) • eAxis 2+(axisRead 3 q) • eAxis 3

def c30rTod5HarmonicLogRatioDerivative (q:E):Mat :=
  Matrix.diagonal ![1,(axisRead 1 q)⁻¹,1,1]

/-- This is the affine Cartesian rescaling of the original harmonic
chart, followed by a true logarithmic receiving leg. Its actual
rescaled four-tensor is a native congruence, so the same original
metric and stationary time survive on every exterior patch. -/
theorem c30rTod5_the_actual_harmonic_log_ratio_dilation_retains_its_complete_cartesian_physical_tensor_and_true_time_slot
    (B:Cov2)(x:SpaceModel)(ε:ℝ)(ep:0<ε)(z:E)(zp:0<axisRead 1 z):
    let ψ:=c30rTod5HarmonicLogRatioShape
    let c:=actualAxisRepack.symm (0,x)
    let F:=fun w:E=>c+ε • ψ w
    let J:=normalizedRindlerShapeJacobian F z
    let D:=c30rTod5HarmonicLogRatioDerivative z
    ContDiffAt ℝ ∞ F z ∧
      (∀q,axisRead 0 (F q)=ε*axisRead 0 q) ∧
      normalizedRindlerShapeJacobian ψ z=D ∧
      (ε⁻¹^2) • (J.transpose*B (F z)*J)=D.transpose*B (F z)*D:=by
  intro ψ c F J D
  have logS:ContDiffAt ℝ ∞ (fun w:E=>Real.log (axisRead 1 w)) z:=
    (Real.contDiffAt_log.mpr zp.ne').comp z (axisRead 1).contDiff.contDiffAt
  have S:ContDiffAt ℝ ∞ ψ z:=by
    unfold ψ c30rTod5HarmonicLogRatioShape
    exact ((((axisRead 0).contDiff.contDiffAt.smul contDiffAt_const).add
        (logS.smul contDiffAt_const)).add ((axisRead 2).contDiff.contDiffAt.smul contDiffAt_const)).add
        ((axisRead 3).contDiff.contDiffAt.smul contDiffAt_const)
  have so:ContDiffAt ℝ ∞ F z:=contDiffAt_const.add (S.const_smul ε)
  have dlog:HasFDerivAt (fun w:E=>Real.log (axisRead 1 w)) ((axisRead 1 z)⁻¹ • axisRead 1) z:=
    (Real.hasDerivAt_log zp.ne').comp_hasFDerivAt z (axisRead 1).hasFDerivAt
  have dψ:HasFDerivAt ψ (((axisRead 0).smulRight (eAxis 0))+(((axisRead 1 z)⁻¹ • axisRead 1).smulRight (eAxis 1))+
      ((axisRead 2).smulRight (eAxis 2))+((axisRead 3).smulRight (eAxis 3))) z:=by
    unfold ψ c30rTod5HarmonicLogRatioShape
    exact ((((axisRead 0).hasFDerivAt.smul_const (eAxis 0)).add (dlog.smul_const (eAxis 1))).add
      ((axisRead 2).hasFDerivAt.smul_const (eAxis 2))).add ((axisRead 3).hasFDerivAt.smul_const (eAxis 3))
  have dj:normalizedRindlerShapeJacobian ψ z=D:=by
    ext i j
    change fderiv ℝ ψ z (eAxis j) i=_
    rw [dψ.fderiv]
    fin_cases i <;> fin_cases j <;> simp [D,c30rTod5HarmonicLogRatioDerivative,ContinuousLinearMap.smulRight_apply,
      eAxis,axisRead,Matrix.diagonal_apply]
  have read(q:E):axisRead 0 (F q)=ε*axisRead 0 q:=by
    have zero:axisRead 0 c=0:=rfl
    change axisRead 0 (c+ε • (ψ q))=_
    rw [map_add,map_smul,zero,zero_add,smul_eq_mul]
    change ε*axisRead 0 (c30rTod5HarmonicLogRatioShape q)=_
    simp [c30rTod5HarmonicLogRatioShape,axisRead,eAxis]
  refine ⟨so,read,dj,?_⟩
  have h:=the_original_two_normal_writer_after_angular_blowup_has_exactly_the_rescaled_signed_metric_with_both_derivative_columns_and_no_remaining_inverse_radius
    B ψ c z ε ep.ne' (S.differentiableAt (by simp))
  change (ε⁻¹^2) • (J.transpose*B (F z)*J)=(normalizedRindlerShapeJacobian ψ z).transpose*
    B (F z)*normalizedRindlerShapeJacobian ψ z at h
  rw [dj] at h
  exact h

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_harmonic_log_ratio_dilation_retains_its_complete_cartesian_physical_tensor_and_true_time_slot

