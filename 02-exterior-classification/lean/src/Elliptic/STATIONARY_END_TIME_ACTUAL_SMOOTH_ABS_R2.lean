import Mathlib.Analysis.Calculus.Deriv.MeanValue
import TOD4_STATIONARY_END_TIME_ACTUAL_SMOOTH_ABS_PRIMITIVE_R2

/-! The concrete primitive is nonnegative, dominates x and is
exactly the positive part outside [-1,1]. It therefore gives
the same normalized soft extrema, rather than a free smoothing. -/
namespace EMClassification.Tod4
open Set Filter Function MeasureTheory
open scoped Topology ContDiff Interval
noncomputable section

theorem actualStationary_time_primitive_exact_negative (x : ℝ) (h : x≤ -1) :
    actualStationaryTimePositivePart x=0 := by
  unfold actualStationaryTimePositivePart
  calc
    _=(∫ y in (-1:ℝ)..x,(0:ℝ)) := by
      apply intervalIntegral.integral_congr
      intro y Y
      rw [uIcc_comm,uIcc_of_le h] at Y
      exact Real.smoothTransition.zero_of_nonpos (by linarith only [Y.2])
    _=0 := by simp

theorem actualStationary_time_primitive_exact_positive (x : ℝ) (h : 1≤x) :
    actualStationaryTimePositivePart x=x := by
  have C : Continuous actualStationaryTimeKernelCDF := actualStationary_time_cutoff_smooth.continuous
  have L : IntervalIntegrable actualStationaryTimeKernelCDF volume (-1:ℝ) 1 := C.intervalIntegrable _ _
  have R : IntervalIntegrable actualStationaryTimeKernelCDF volume 1 x := C.intervalIntegrable _ _
  have e := intervalIntegral.integral_add_adjacent_intervals L R
  have E : (∫ y in (1:ℝ)..x,actualStationaryTimeKernelCDF y)=x-1 := by
    calc
      _=(∫ y in (1:ℝ)..x,(1:ℝ)) := by
        apply intervalIntegral.integral_congr
        intro y Y
        rw [uIcc_of_le h] at Y
        exact Real.smoothTransition.one_of_one_le (by linarith only [Y.1])
      _=x-1 := by simp
  change (∫ y in (-1:ℝ)..1,actualStationaryTimeKernelCDF y)+
    (∫ y in (1:ℝ)..x,actualStationaryTimeKernelCDF y)=actualStationaryTimePositivePart x at e
  rw [actualStationary_time_cutoff_mass_between_neg_one_and_one,E] at e
  linarith only [e]

theorem actualStationary_time_primitive_dominates (x : ℝ) :
    0≤actualStationaryTimePositivePart x ∧ x≤actualStationaryTimePositivePart x := by
  have D := actualStationary_time_primitive_hasDeriv
  let H := actualStationaryTimePositivePart
  have hm : Monotone H := by
    apply monotoneOn_univ.mp
    apply monotoneOn_of_deriv_nonneg (convex_univ : Convex ℝ (univ:Set ℝ))
    · exact actualStationary_time_primitive_smooth.continuous.continuousOn
    · intro y _
      exact (D y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(D y).deriv]
      exact Real.smoothTransition.nonneg _
  have km : Monotone (fun y : ℝ=>y-H y) := by
    have Q (y : ℝ) : HasDerivAt (fun z : ℝ=>z-H z) (1-actualStationaryTimeKernelCDF y) y :=
      (hasDerivAt_id y).sub (D y)
    apply monotoneOn_univ.mp
    apply monotoneOn_of_deriv_nonneg (convex_univ : Convex ℝ (univ:Set ℝ))
    · exact (continuous_id.sub actualStationary_time_primitive_smooth.continuous).continuousOn
    · intro y _
      exact (Q y).differentiableAt.differentiableWithinAt
    · intro y _
      rw [(Q y).deriv]
      exact sub_nonneg.mpr (Real.smoothTransition.le_one _)
  constructor
  · rcases le_total x (-1:ℝ) with e | e
    · rw [actualStationary_time_primitive_exact_negative x e]
    · have b := hm e
      rw [show H (-1)=0 from actualStationary_time_primitive_exact_negative _ le_rfl] at b
      exact b
  · rcases le_total x 1 with e | e
    · have b := km e
      change x-H x≤1-H 1 at b
      rw [show H 1=1 from actualStationary_time_primitive_exact_positive _ le_rfl,sub_self] at b
      exact sub_nonpos.mp b
    · rw [actualStationary_time_primitive_exact_positive x e]

def actualStationaryTimeMatchingSmoothAbs : ActualStationarySmoothAbs where
  value := fun x=>2*actualStationaryTimePositivePart x-x
  deriv := fun x=>2*actualStationaryTimeKernelCDF x-1
  smooth := (contDiff_const.mul actualStationary_time_primitive_smooth).sub contDiff_id
  hasDeriv := fun x=>((actualStationary_time_primitive_hasDeriv x).const_mul 2).sub (hasDerivAt_id x)
  derivativeBounds := fun x=>by
    have a : 0≤actualStationaryTimeKernelCDF x := Real.smoothTransition.nonneg _
    have b : actualStationaryTimeKernelCDF x≤1 := Real.smoothTransition.le_one _
    exact ⟨by linarith only [a],by linarith only [b]⟩
  majorant := fun x=>by
    have h := actualStationary_time_primitive_dominates x
    rcases le_total x 0 with a|a
    · rw [abs_of_nonpos a]; linarith only [h.1]
    · rw [abs_of_nonneg a]; linarith only [h.2]
  exactOutside := fun x X=>by
    rcases le_total x 0 with a|a
    · rw [abs_of_nonpos a] at X ⊢
      rw [actualStationary_time_primitive_exact_negative x (by linarith only [X])]
      ring
    · rw [abs_of_nonneg a] at X ⊢
      rw [actualStationary_time_primitive_exact_positive x X]
      ring

end
end EMClassification.Tod4

#print axioms EMClassification.Tod4.actualStationary_time_primitive_exact_negative
#print axioms EMClassification.Tod4.actualStationary_time_primitive_exact_positive
#print axioms EMClassification.Tod4.actualStationaryTimeMatchingSmoothAbs
