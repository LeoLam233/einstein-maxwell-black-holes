import TOD4_STATIONARY_END_TIME_SOFT_MATCH
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! A concrete smooth convex replacement for |x|. The cutoff
has width one and its derivative is an even unit-mass kernel
supported strictly within (-1,1). We use its primitive, which
is the same smoothed positive part, for the scalar identities. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval
noncomputable section

def actualStationaryTimeKernelCDF (x : ℝ) : ℝ :=
  Real.smoothTransition (x+1/2)

theorem actualStationary_time_cutoff_smooth : ContDiff ℝ ∞ actualStationaryTimeKernelCDF :=
  Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)

theorem actualStationary_time_cutoff_even_complement (x : ℝ) :
    actualStationaryTimeKernelCDF x+actualStationaryTimeKernelCDF (-x)=1 := by
  let y := x+1/2
  have hy : -x+1/2=1-y := by dsimp only [y]; ring
  unfold actualStationaryTimeKernelCDF Real.smoothTransition
  rw [hy,show 1-(1-y)=y by ring]
  change expNegInvGlue y/(expNegInvGlue y+expNegInvGlue (1-y))+
    expNegInvGlue (1-y)/(expNegInvGlue (1-y)+expNegInvGlue y)=1
  rw [show expNegInvGlue (1-y)+expNegInvGlue y=expNegInvGlue y+expNegInvGlue (1-y) from add_comm _ _]
  rw [←add_div]
  exact div_self (Real.smoothTransition.pos_denom y).ne'

theorem actualStationary_time_cutoff_mass_between_neg_one_and_one :
    (∫ x in (-1:ℝ)..1,actualStationaryTimeKernelCDF x)=1 := by
  let f := actualStationaryTimeKernelCDF
  let I := ∫ x in (-1:ℝ)..1,f x
  have fc : Continuous f := actualStationary_time_cutoff_smooth.continuous
  have ic : IntervalIntegrable f volume (-1:ℝ) 1 := fc.intervalIntegrable _ _
  have nc : IntervalIntegrable (fun x : ℝ=>f (-x)) volume (-1:ℝ) 1 :=
    (fc.comp continuous_neg).intervalIntegrable _ _
  have nI : (∫ x in (-1:ℝ)..1,f (-x))=I := by
    rw [intervalIntegral.integral_comp_neg,neg_neg]
  have S : (fun x : ℝ=>f x+f (-x))=fun _=> (1:ℝ) :=
    funext actualStationary_time_cutoff_even_complement
  have h : I+I=2 := by
    calc
      I+I=I+(∫ x in (-1:ℝ)..1,f (-x)) := congrArg (fun a : ℝ=>I+a) nI.symm
      _=(∫ x in (-1:ℝ)..1,(f x+f (-x))) := (intervalIntegral.integral_add ic nc).symm
      _=(∫ x in (-1:ℝ)..1,(1:ℝ)) := by rw [S]
      _=2 := by norm_num
  change I=1
  linarith only [h]

def actualStationaryTimePositivePart (x : ℝ) := ∫ y in (-1:ℝ)..x,actualStationaryTimeKernelCDF y

theorem actualStationary_time_primitive_hasDeriv (x : ℝ) :
    HasDerivAt actualStationaryTimePositivePart (actualStationaryTimeKernelCDF x) x := by
  have C := actualStationary_time_cutoff_smooth.continuous
  exact intervalIntegral.integral_hasDerivAt_right (C.intervalIntegrable _ _)
    (C.continuousOn.stronglyMeasurableAtFilter (μ:=volume) isOpen_univ x (by simp)) C.continuousAt

theorem actualStationary_time_primitive_smooth : ContDiff ℝ ∞ actualStationaryTimePositivePart := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x=>(actualStationary_time_primitive_hasDeriv x).differentiableAt,?_⟩
  rw [funext (fun x=>(actualStationary_time_primitive_hasDeriv x).deriv)]
  exact actualStationary_time_cutoff_smooth

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualStationary_time_cutoff_even_complement
#print axioms EMClassification.Tod4.actualStationary_time_cutoff_mass_between_neg_one_and_one
#print axioms EMClassification.Tod4.actualStationary_time_primitive_smooth
