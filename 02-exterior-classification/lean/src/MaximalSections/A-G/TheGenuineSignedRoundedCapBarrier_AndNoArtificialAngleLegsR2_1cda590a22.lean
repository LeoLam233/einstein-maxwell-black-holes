import C30RTod5TheActualPureInnerSignedRoomHasOneLinearPhysicalRadiusRechartThatKeepsItsClockAndBothOriginalAnglesR2
import C30RTod5TheOriginalUnroundedBarrierHeightAndItsActualRescaledClockDifferOnlyByTheSameStationaryConstant

namespace EMClassification.Tod4
open Set Filter Function Matrix
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

def c30rTod5TrueRoundedCapHeightSlope (h:ℝ→ℝ)(sg:ℝ):GraphSlopeField:=
  fun z j=>if j=0 then sg*deriv h (z 1) else 0

/-- Every component of the barrier conormal is the differential of
the same actual height. The unrounded signed gap is used for the
radial leg, including the artificial seam; no angular slope is
introduced by the rounded radius in the metric. -/
theorem c30rTod5_the_original_signed_cap_defining_clock_has_exactly_its_true_single_radial_height_covector
    (h:ℝ→ℝ)(sg:ℝ)(z:SpaceTimeModel)(hD:DifferentiableAt ℝ h (z 1)):
    let φ:SpaceTimeModel→ℝ:=fun w=>w 0-sg*h (w 1)
    DifferentiableAt ℝ φ z ∧
      graphActualClockCovector φ z=actualFillingTimeGraphConormal (c30rTod5TrueRoundedCapHeightSlope h sg z):=by
  intro φ
  have der:HasFDerivAt φ ((axisRead 0)-sg • (fderiv ℝ h (z 1)).comp (axisRead 1)) z:=by
    exact (axisRead 0).hasFDerivAt.sub ((hD.hasFDerivAt.comp z (axisRead 1).hasFDerivAt).const_mul sg)
  refine ⟨der.differentiableAt,?_⟩
  funext i
  change fderiv ℝ φ z (eAxis i)=_
  rw [der.fderiv]
  cases i using Fin.cases with
  | zero=>simp [actualFillingTimeGraphConormal,show (axisRead 0) (eAxis 0)=1 from rfl,
      show (axisRead 1) (eAxis 0)=0 from rfl]
  | succ i=>
    have a₀:(axisRead 0) (eAxis i.succ)=0:=by fin_cases i <;> rfl
    have a₁:(axisRead 1) (eAxis i.succ)=if i=0 then 1 else 0:=by fin_cases i <;> rfl
    change (axisRead 0) (eAxis i.succ)-sg*(fderiv ℝ h (z 1)) ((axisRead 1) (eAxis i.succ))=
      -(if i=0 then sg*deriv h (z 1) else 0)
    rw [a₀,a₁]
    by_cases e:i=0
    · rw [if_pos e,if_pos e,zero_sub]
      rfl
    · rw [if_neg e,if_neg e,map_zero,mul_zero,sub_zero,neg_zero]

theorem c30rTod5_the_same_original_even_cap_height_gives_native_differentiable_slope_in_every_true_four_room
    (h:ℝ→ℝ)(sg:ℝ)(z:SpaceTimeModel)(hC:ContDiffAt ℝ 2 h (z 1)):
    ∀ j,DifferentiableAt ℝ (fun w=>c30rTod5TrueRoundedCapHeightSlope h sg w j) z:=by
  have D:ContDiffAt ℝ 1 (fderiv ℝ h) (z 1):=hC.fderiv_right (m:=1) (by norm_num)
  let ev : (ℝ→L[ℝ]ℝ)→L[ℝ]ℝ:=ContinuousLinearMap.apply ℝ ℝ 1
  have R:DifferentiableAt ℝ (deriv h) (z 1):=ev.differentiableAt.comp (z 1) (D.differentiableAt (by norm_num))
  intro j
  by_cases e:j=0
  · have r:DifferentiableAt ℝ (fun w=>sg*deriv h ((axisRead 1) w)) z:=
      ((R.hasFDerivAt.comp z (axisRead 1).hasFDerivAt).const_mul sg).differentiableAt
    have E(w:SpaceTimeModel):(axisRead 1) w=w 1:=rfl
    simpa only [c30rTod5TrueRoundedCapHeightSlope,e,if_true,E] using r
  · simpa only [c30rTod5TrueRoundedCapHeightSlope,e,if_false] using
      (differentiableAt_const (c:=(0:ℝ)) (x:=z))

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_original_signed_cap_defining_clock_has_exactly_its_true_single_radial_height_covector
#print axioms EMClassification.Tod4.c30rTod5_the_same_original_even_cap_height_gives_native_differentiable_slope_in_every_true_four_room
