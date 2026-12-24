import integration_tod3.SpinActualPeriodicGraph
import integration_tod3.SpinActualUnitTorusMeasure
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Actual real Fourier test shapes in the ordered physical variables.
Both components of every genuine AddTorus character are smooth
periodic functions, and each real coordinate derivative stays in the
same two-dimensional frequency space. -/
namespace EMClassification.Tod3.SpinWeak
open Set Filter Function MeasureTheory SpinCompactness
open scoped ContDiff ENNReal BigOperators
noncomputable section

abbrev PeriodFrequency := Fin 3→ℤ

def physicalCubeAxisCL (i : Fin 3) : CubePoint→L[ℝ] ℝ :=
  ![(ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ),
    ContinuousLinearMap.snd ℝ (ℝ×ℝ) ℝ] i

theorem physicalCubeAxisCL_read (x : CubePoint) (i : Fin 3) :
    physicalCubeAxisCL i x=cubeAxisPiEquiv.symm x i := by
  rw [cubeAxisPi_symm_read]
  fin_cases i <;> rfl

theorem physicalCubeAxisCL_basis (i j : Fin 3) :
    physicalCubeAxisCL i (cubeCoordinate j)=(if i=j then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> rfl

def physicalCubeFourierPhase (n : PeriodFrequency) : CubePoint→L[ℝ] ℝ :=
  (2*Real.pi) • (∑ i,(n i:ℝ)•physicalCubeAxisCL i)

theorem physicalCubeFourierPhase_value (n : PeriodFrequency) (x : CubePoint) :
    physicalCubeFourierPhase n x=2*Real.pi*(∑ i,(n i:ℝ)*cubeAxisPiEquiv.symm x i) := by
  simp only [physicalCubeFourierPhase,smul_apply,sum_apply,smul_eq_mul,physicalCubeAxisCL_read]

theorem physicalCubeFourierPhase_axis (n : PeriodFrequency) (i : Fin 3) :
    physicalCubeFourierPhase n (cubeCoordinate i)=2*Real.pi*(n i:ℝ) := by
  simp [physicalCubeFourierPhase,smul_apply,sum_apply,physicalCubeAxisCL_basis,
    Finset.sum_ite_eq',mul_ite,smul_eq_mul]

def actualRealCubeMode (n : PeriodFrequency) (b : Bool) (x : CubePoint) : ℝ :=
  if b then Real.sin (physicalCubeFourierPhase n x) else Real.cos (physicalCubeFourierPhase n x)

theorem actualRealCubeMode_smooth (n : PeriodFrequency) (b : Bool) :
    ContDiff ℝ ∞ (actualRealCubeMode n b) := by
  cases b
  · exact Real.contDiff_cos.comp (physicalCubeFourierPhase n).contDiff
  · exact Real.contDiff_sin.comp (physicalCubeFourierPhase n).contDiff

theorem actualRealCubeMode_periodic (n : PeriodFrequency) (b : Bool) :
    IsCubePeriodic 1 (actualRealCubeMode n b) := by
  intro i x
  have E : physicalCubeFourierPhase n (x+(1:ℝ)•cubeCoordinate i)=
      physicalCubeFourierPhase n x+(n i:ℝ)*(2*Real.pi) := by
    rw [one_smul,map_add,physicalCubeFourierPhase_axis,mul_comm (2*Real.pi)]
  cases b
  · change Real.cos (physicalCubeFourierPhase n (x+(1:ℝ)•cubeCoordinate i))=_
    rw [E,Real.cos_add_int_mul_two_pi]
    rfl
  · change Real.sin (physicalCubeFourierPhase n (x+(1:ℝ)•cubeCoordinate i))=_
    rw [E,Real.sin_add_int_mul_two_pi]
    rfl

theorem actualRealCubeMode_directional (n : PeriodFrequency) (b : Bool) (i : Fin 3) :
    chartDirectional (cubeCoordinate i) (actualRealCubeMode n b)=
      (if b then 2*Real.pi*(n i:ℝ) else -(2*Real.pi*(n i:ℝ)))•actualRealCubeMode n (!b) := by
  funext x
  have h := (physicalCubeFourierPhase n).hasFDerivAt (x:=x)
  cases b
  · have D := (Real.hasDerivAt_cos (physicalCubeFourierPhase n x)).comp_hasFDerivAt x h
    change fderiv ℝ (Real.cos ∘ physicalCubeFourierPhase n) x (cubeCoordinate i)=
      -(2*Real.pi*(n i:ℝ))*Real.sin (physicalCubeFourierPhase n x)
    rw [D.fderiv]
    change -Real.sin (physicalCubeFourierPhase n x)*physicalCubeFourierPhase n (cubeCoordinate i)=_
    rw [physicalCubeFourierPhase_axis]
    ring
  · have D := (Real.hasDerivAt_sin (physicalCubeFourierPhase n x)).comp_hasFDerivAt x h
    change fderiv ℝ (Real.sin ∘ physicalCubeFourierPhase n) x (cubeCoordinate i)=
      2*Real.pi*(n i:ℝ)*Real.cos (physicalCubeFourierPhase n x)
    rw [D.fderiv]
    change Real.cos (physicalCubeFourierPhase n x)*physicalCubeFourierPhase n (cubeCoordinate i)=_
    rw [physicalCubeFourierPhase_axis]
    ring

theorem actualCubeFourier_complex (n : PeriodFrequency) (x : CubePoint) :
    UnitAddTorus.mFourier n (unitPhysicalCubeTorus x)=
      Complex.exp ((physicalCubeFourierPhase n x:ℝ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier,ContinuousMap.coe_mk,unitPhysicalCubeTorus,fourier_coe_apply,
    Complex.ofReal_one,div_one]
  rw [←Complex.exp_sum,physicalCubeFourierPhase_value]
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actualCubeFourier_re (n : PeriodFrequency) (x : CubePoint) :
    (UnitAddTorus.mFourier n (unitPhysicalCubeTorus x)).re=actualRealCubeMode n false x := by
  rw [actualCubeFourier_complex,Complex.exp_ofReal_mul_I_re]
  rfl

theorem actualCubeFourier_im (n : PeriodFrequency) (x : CubePoint) :
    (UnitAddTorus.mFourier n (unitPhysicalCubeTorus x)).im=actualRealCubeMode n true x := by
  rw [actualCubeFourier_complex,Complex.exp_ofReal_mul_I_im]
  rfl

#print axioms actualRealCubeMode_periodic
#print axioms actualRealCubeMode_directional
#print axioms actualCubeFourier_re
#print axioms actualCubeFourier_im
end
end EMClassification.Tod3.SpinWeak
