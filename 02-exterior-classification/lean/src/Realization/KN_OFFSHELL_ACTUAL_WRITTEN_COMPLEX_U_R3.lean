import TOD2_REALIZATION_KN_OFFSHELL_ORIGINAL_COMPLEX_DERIVATIVES_R3
import TOD2_REALIZATION_KN_OFFSHELL_ORIGINAL_PENCIL_FORMS_R4
import integration_tod3.StationaryMaxwellActualChart
import TOD2_REALIZATION_KN_ACTUAL_POSITIVE_ORIENTATION_BOX_R4

/-! Actual positively oriented written chart q=-cos(theta). The
coordinate covector in dU is evaluated by the existing dSlot, not
by a formal differentiation operator substituted in its place. -/
namespace EMClassification.KNConverse
open EMClassification.Tod3.StationaryTransform EMClassification.Tod3.StationaryPrimitive
open Set Function
open scoped ContDiff
noncomputable section
set_option autoImplicit false
local notation "X" => SpaceTimeModel

def knWrittenComplexArgument (a:ℝ) : X→L[ℝ]ℂ :=
  Complex.ofRealCLM.comp (axisRead 1)-
    (Complex.I*(a:ℂ)) • Complex.ofRealCLM.comp (axisRead 2)

def knWrittenComplexU (a:ℝ) (z:X) : ℂ :=
  (knWrittenComplexArgument a z)⁻¹

theorem kn_actual_written_positive_oriented_U_read (a:ℝ) (z:X) :
    knWrittenComplexU a z=knNormalizedComplexInv (axisRead 1 z) a (-axisRead 2 z) := by
  unfold knWrittenComplexU knWrittenComplexArgument knNormalizedComplexInv
  congr 1
  change ((axisRead 1 z:ℝ):ℂ)-Complex.I*(a:ℂ)*((axisRead 2 z:ℝ):ℂ)=_
  rw [Complex.ofReal_neg]
  ring

theorem kn_actual_written_Complex_U_dSlot (a:ℝ) (z:X) (r0:0<axisRead 1 z) (i:KIx) :
    DifferentiableAt ℝ (knWrittenComplexU a) z ∧
      dSlot (knWrittenComplexU a) z i=-(knWrittenComplexU a z)^2*
      (knCot 1 i-Complex.I*(a:ℂ)*knCot 2 i) := by
  let L := knWrittenComplexArgument a
  have neq : L z≠0 := by
    intro h
    have q := congrArg Complex.re h
    change (((axisRead 1 z:ℝ):ℂ)-Complex.I*(a:ℂ)*((axisRead 2 z:ℝ):ℂ)).re=0 at q
    simp [Complex.sub_re,Complex.mul_re,Complex.mul_im] at q
    exact r0.ne' q
  have lm : HasFDerivAt L L z := L.hasFDerivAt
  have inv := (hasDerivAt_inv neq).hasFDerivAt.restrictScalars ℝ
  have H := inv.comp z lm
  have HA : HasFDerivAt (knWrittenComplexU a)
      ((ContinuousLinearMap.toSpanSingleton ℂ (-(L z^2)⁻¹)).restrictScalars ℝ |>.comp L) z := H
  refine ⟨HA.differentiableAt,?_⟩
  unfold dSlot
  rw [HA.fderiv]
  have B (j:KIx) : ((axisRead j (eAxis i):ℝ):ℂ)=knCot j i := by
    unfold knCot
    by_cases h:i=j
    · subst j
      simp [axisRead,eAxis]
    · have h' := Ne.symm h
      simp [axisRead,eAxis,h,h']
  have read : L (eAxis i)=knCot 1 i-Complex.I*(a:ℂ)*knCot 2 i := by
    change ((axisRead 1 (eAxis i):ℝ):ℂ)-
      Complex.I*(a:ℂ)*((axisRead 2 (eAxis i):ℝ):ℂ)=_
    rw [B,B]
  change L (eAxis i) * (-(L z^2)⁻¹)=_
  rw [read,←inv_pow]
  change (knCot 1 i-Complex.I*(a:ℂ)*knCot 2 i)*(-((L z)⁻¹)^2)
    =-((L z)⁻¹)^2*(knCot 1 i-Complex.I*(a:ℂ)*knCot 2 i)
  ring

end
end EMClassification.KNConverse
#print axioms EMClassification.KNConverse.kn_actual_written_positive_oriented_U_read
#print axioms EMClassification.KNConverse.kn_actual_written_Complex_U_dSlot
