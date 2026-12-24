import C30RSeatEndsEveryActualSignedPeriodicGaussianRoomHasItsOwnCompactMaterialPeriodAndACommonTwoSidedCornerNeighborhoodForAllItsPhysicalCoefficientsR2
import TOD2_CORNER_GNC_ACTUAL_COMPLETED_PHYSICAL_FARADAY_R8
open Set Filter Function Topology TopologicalSpace MeasureTheory
open scoped Topology ContDiff Interval
namespace EMClassification.C30RSeatEnds
open EMClassification ClassificationInput WedgeEdge
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

/-- The other two labels and the second null variable remain fixed. -/
def physicalCornerASegment (x:SpaceTimeModel)(t:ℝ):SpaceTimeModel:=
  x+(t-1) • ((axisRead 0 x) • eAxis 0)
def physicalCornerAFactor (f:SpaceTimeModel→ℝ)(x:SpaceTimeModel):ℝ:=
  ∫t in (0:ℝ)..1,chartPartial f (physicalCornerASegment x t) 0

theorem smooth_division_of_the_completed_generator_component_by_the_first_null_axis_on_its_own_true_corner_room
    (U:Opens SpaceTimeModel)(stable:∀z∈U,MapsTo (physicalCornerASegment z) (Icc (0:ℝ) 1) U)
    (f:SpaceTimeModel→ℝ)(smooth:ContDiffOn ℝ ∞ f U)(vanish:∀z∈U,axisRead 0 z=0→f z=0):
    ContDiffOn ℝ ∞ (physicalCornerAFactor f) U ∧
      ∀z∈U,f z=axisRead 0 z*physicalCornerAFactor f z:=by
  have param:ContDiff ℝ ∞ (fun w:SpaceTimeModel×ℝ=>physicalCornerASegment w.1 w.2):=by
    unfold physicalCornerASegment;fun_prop
  have first:ContDiffOn ℝ ∞ (fun w=>chartPartial f w 0) U:=((smooth.fderiv_of_isOpen U.isOpen (by simp)).clm_apply contDiffOn_const)
  refine ⟨gnc_actual_smooth_parameter_integral_on_open (fun w:SpaceTimeModel×ℝ=>chartPartial f (physicalCornerASegment w.1 w.2) 0) U U.isOpen (fun z hz t ht=>
    ((first _ (stable z hz ht)).contDiffAt (U.isOpen.mem_nhds (stable z hz ht))).comp (f:=fun w:SpaceTimeModel×ℝ=>physicalCornerASegment w.1 w.2) (z,t) param.contDiffAt),?_⟩
  intro z hz
  let L:=physicalCornerASegment z;let A:=axisRead 0 z
  have s0:axisRead 0 (L 0)=0:=by simp [L,A,physicalCornerASegment,axisRead,eAxis]
  have s1:L 1=z:=by simp [L,physicalCornerASegment]
  have der(t:ℝ):HasDerivAt L (A • eAxis 0) t:=by
    change HasDerivAt (fun v:ℝ=>z+(v-1) • (A • eAxis 0)) (A • eAxis 0) t
    convert! ((((hasDerivAt_id' t).sub_const 1).smul_const (A • eAxis 0)).const_add z) using 1 <;> simp
  have dF(t:ℝ)(ht:t∈uIcc (0:ℝ) 1):HasDerivAt (f ∘ L) (A*chartPartial f (L t) 0) t:=by
    have hin:L t∈U:=stable z hz (by rwa [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] at ht)
    have price:=((smooth _ hin).contDiffAt (U.isOpen.mem_nhds hin)).differentiableAt (by decide)
    simpa only [chartPartial,map_smul,smul_eq_mul] using price.hasFDerivAt.comp_hasDerivAt t (der t)
  have continuous:Continuous L:=by dsimp [L,physicalCornerASegment];fun_prop
  have integrable:IntervalIntegrable (fun t=>A*chartPartial f (L t) 0) volume 0 1:=by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (show (0:ℝ)≤1 by norm_num)]
    exact continuousOn_const.mul (first.continuousOn.comp continuous.continuousOn (stable z hz))
  have integral:=intervalIntegral.integral_eq_sub_of_hasDerivAt dF integrable
  rw [intervalIntegral.integral_const_mul] at integral
  change A*(∫t in (0:ℝ)..1,chartPartial f (L t) 0)=f (L 1)-f (L 0) at integral
  rw [s1,vanish (L 0) (stable z hz (by norm_num)) s0,sub_zero] at integral
  exact integral.symm

/-- In the actual smooth completion the first angular-longitudinal
component is zero on A=0 because the original mean samples *exactly*
r=0 there at the same physical angular label for every time. This
works for real or imaginary Maxwell coefficients separately. -/
theorem the_completed_physical_Faraday_null_row_vanishes_on_its_first_axis_and_has_its_own_smooth_regular_division
    (O:Set SpaceTimeModel)(alltime:∀x∈O,∀t:ℝ,x+t • eAxis 0∈O)(κ P:ℝ)
    (U:Opens SpaceTimeModel)(core:MapsTo (gncActualMeanSmoothQuadrantCore κ) U O)
    (stable:∀z∈U,MapsTo (physicalCornerASegment z) (Icc (0:ℝ) 1) U)
    (F:SpaceTimeModel→ℝ)(zero:∀x∈O,axisRead 1 x=0→F x=0)
    (smooth:ContDiffOn ℝ ∞ (gncActualCompletedCornerCoefficient κ P F) U):
    let f:=gncActualCompletedCornerCoefficient κ P F
    ContDiffOn ℝ ∞ (physicalCornerAFactor f) U ∧ ∀z∈U,f z=axisRead 0 z*physicalCornerAFactor f z:=by
  intro f
  apply smooth_division_of_the_completed_generator_component_by_the_first_null_axis_on_its_own_true_corner_room U stable f smooth
  intro z hz zr
  have core0:axisRead 1 (gncActualMeanSmoothQuadrantCore κ z)=0:=by
    simp [gncActualMeanSmoothQuadrantCore,axisRead,eAxis,show z 0=0 from zr]
  have mean:∀t:ℝ,F (gncActualMeanSmoothQuadrantCore κ z+(P*t) • eAxis 0)=0:=by
    intro t;apply zero _ (alltime _ (core hz) _)
    rw [map_add,map_smul,core0];simp [axisRead,eAxis]
  change gncActualCompletedCornerCoefficient κ P F z=0
  unfold gncActualCompletedCornerCoefficient gncActualZeroOutsideOpenQuadrant
  have no:¬(0<z 0 ∧ 0<z 1):=by rintro ⟨h,_⟩;rw [show z 0=0 from zr] at h;exact lt_irrefl _ h
  rw [if_neg no,add_zero]
  unfold gncActualNormalizedTimeAverage
  simp only [mean,intervalIntegral.integral_zero]

end
end EMClassification.C30RSeatEnds
#print axioms EMClassification.C30RSeatEnds.the_completed_physical_Faraday_null_row_vanishes_on_its_first_axis_and_has_its_own_smooth_regular_division
