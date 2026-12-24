import TOD2_CORNER_GNC_ACTUAL_INVERSE_AND_CHRISTOFFEL_R3
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace EMClassification.Tod4
open Set Filter Function Matrix WedgeEdge
open Tod3.StationaryPrimitive
open scoped Topology ContDiff BigOperators
noncomputable section
set_option autoImplicit false

def c30rTod5GaussianRawPowerClock (a σ : ℝ) (z : SpaceTimeModel) : ℝ :=
  σ*(axisRead 0 z+a*(axisRead 1 z)⁻¹)

def c30rTod5GaussianRawLogDepth (z : SpaceTimeModel) : ℝ :=
  -Real.log (axisRead 1 z)

def c30rTod5GaussianSpatialTemporalColumns (a σ r : ℝ) (w : ℝ×(ℝ×(ℝ×ℝ))) :
    SpaceTimeModel :=
  (σ*r⁻¹*w.1+(a/r)*w.2.1) • eAxis 0 + (r*w.2.1) • eAxis 1 +
    w.2.2.1 • eAxis 2 + w.2.2.2 • eAxis 3

/-- The true chart time and the true negative log radius, evaluated on
the tagged normalized vectors of the same physical shape. The power
clock has no skew angular coefficient. The reparametrized radial
column is tangent to its zero slices without setting the measured
stationary shift to zero. -/
theorem c30rTod5_the_actual_gaussian_power_clock_and_log_depth_have_exact_original_derivatives_in_their_shared_scaled_shear
    (a σ : ℝ) (σ₂ : σ^2=1) (z : SpaceTimeModel) (rp : 0<axisRead 1 z) :
    let r:=axisRead 1 z
    let T:=c30rTod5GaussianRawPowerClock a σ
    let L:=c30rTod5GaussianRawLogDepth
    DifferentiableAt ℝ T z ∧ DifferentiableAt ℝ L z ∧
      (∀w,fderiv ℝ T z (c30rTod5GaussianSpatialTemporalColumns a σ r w)=r⁻¹*w.1) ∧
      (∀w,fderiv ℝ L z (c30rTod5GaussianSpatialTemporalColumns a σ r w)= -w.2.1) ∧
      fderiv ℝ T z (-σ • eAxis 1)=a/r^2 := by
  intro r T L
  have r0 : r≠0 := rp.ne'
  let D : SpaceTimeModel→L[ℝ]ℝ :=
    σ • (axisRead 0+a • ((-((r^2)⁻¹)) • axisRead 1))
  let U : SpaceTimeModel→L[ℝ]ℝ := -(r⁻¹ • axisRead 1)
  have iv : HasDerivAt Inv.inv (-((r^2)⁻¹)) r := hasDerivAt_inv r0
  have ih : HasFDerivAt (fun y:SpaceTimeModel=>(axisRead 1 y)⁻¹) ((-((r^2)⁻¹)) • axisRead 1) z :=
    iv.comp_hasFDerivAt z (axisRead 1).hasFDerivAt
  have tt : HasFDerivAt T D z :=
    ((axisRead 0).hasFDerivAt.add (ih.const_smul a)).const_smul σ
  have dl : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log r0
  have ld : HasFDerivAt (Real.log∘(axisRead 1:SpaceTimeModel→ℝ)) (r⁻¹ • axisRead 1) z :=
    dl.comp_hasFDerivAt z (axisRead 1).hasFDerivAt
  have ll : HasFDerivAt L U z := ld.neg
  have row (i j:Ix4) : axisRead i (eAxis j)=if i=j then 1 else 0 := by
    simp [axisRead,eAxis,eq_comm]
  refine ⟨tt.differentiableAt,ll.differentiableAt,?_,?_,?_⟩
  · intro w
    rw [tt.fderiv]
    simp only [D,c30rTod5GaussianSpatialTemporalColumns,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply,map_add,map_smul,row,smul_eq_mul,ite_true]
    norm_num
    field_simp [r0]
    linear_combination w.1 * σ₂
  · intro w
    rw [ll.fderiv]
    simp only [U,c30rTod5GaussianSpatialTemporalColumns,ContinuousLinearMap.neg_apply,
      ContinuousLinearMap.smul_apply,map_add,map_smul,row,smul_eq_mul,ite_true]
    norm_num
    field_simp [r0]
  · rw [tt.fderiv]
    simp only [D,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,
      map_smul,row,smul_eq_mul,ite_true]
    norm_num
    field_simp [r0]
    linear_combination a * σ₂

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_actual_gaussian_power_clock_and_log_depth_have_exact_original_derivatives_in_their_shared_scaled_shear