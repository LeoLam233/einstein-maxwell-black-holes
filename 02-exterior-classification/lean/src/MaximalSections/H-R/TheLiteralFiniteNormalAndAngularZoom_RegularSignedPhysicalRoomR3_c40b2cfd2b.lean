import C30RTod6UnequalPositiveUnits
import C30RTod5TheSameActualOldFiniteRindlerClockHasItsExactRadiusNormalizedRegularCovectorOnTheWholeBoundedBoostStripR3
import C30RTod5TheTimeOneTravelPhaseAndBothPhysicalScaleColumnsMakeOneExactInvertibleNativeSwitchFrameR2
import C30RTod5TheSameSignedPositiveRindlerWriterItselfPaysTheTrueRectangularWeightedAngleReserveOnItsLiteralPhysicalNormalAndAngularBlowupR2

namespace EMClassification.Tod4
open Set Filter Function ContinuousLinearMap C30RSeatEnds
open Tod3.ChartCovariance Tod3.SpinClifford
open scoped Topology ContDiff
noncomputable section
set_option autoImplicit false

local notation "Ω" => (ℝ×ℝ)
local notation "E" => SpaceTimeModel
def c30rTod5ActualRegularPositiveFiniteZoom (κ ε:ℝ)(y:Ω)(z:E):E :=
  c30rTod5CanonicalTravelSlots.symm (c30rTod5NativeFiniteRindlerPoint (ε*axisRead 1 z) (κ*axisRead 0 z)
    (y.1+ε*axisRead 2 z,y.2+ε*axisRead 3 z))

def c30rTod5ActualRegularFiniteTime (κ:ℝ)(z:E):ℝ :=
  c30rTod5NativeFiniteRindlerClock κ 1 (c30rTod5CanonicalTravelSlots z)

/-- The genuine regular receiver of a physical radial and angular
zoom uses the very same two original positive null axes after
choosing the physical normal units. Its actual regular clock has
the same time slot on the whole open positive test room. -/
theorem c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room
    (μ ν κ ε:ℝ)(kp:0<κ)(ep:0<ε)(y:Ω):
    let F:=c30rTod5ActualRegularPositiveFiniteZoom κ ε y
    let t:=c30rTod5ActualRegularFiniteTime κ
    ContDiff ℝ ∞ F ∧
      (∀z,c30rTod6PhysicalNullRelabel μ ν (F z)=
        c30rTod5LiftArmScreen y+ε • actualTwoRatioRindlerShape μ ν κ z) ∧
      ∀z:E,0<axisRead 1 z→(t∘F)=ᶠ[𝓝 z] (axisRead 0) ∧ DifferentiableAt ℝ t (F z):=by
  intro F t
  have phase:ContDiff ℝ ∞ (fun z:E=>κ*axisRead 0 z):=contDiff_const.mul (axisRead 0).contDiff
  have phase₀:ContDiff ℝ ∞ (fun z:E=>Real.sinh (κ*axisRead 0 z)):=Real.contDiff_sinh.comp phase
  have phase₁:ContDiff ℝ ∞ (fun z:E=>Real.cosh (κ*axisRead 0 z)):=Real.contDiff_cosh.comp phase
  have X:ContDiff ℝ ∞ (fun z:E=>ε*axisRead 1 z):=contDiff_const.mul (axisRead 1).contDiff
  have Ts:ContDiff ℝ ∞ F:=
    c30rTod5CanonicalTravelSlots.symm.contDiff.comp ((X.mul phase₀).prodMk ((X.mul phase₁).prodMk
      ((contDiff_const.add (contDiff_const.mul (axisRead 2).contDiff)).prodMk
        (contDiff_const.add (contDiff_const.mul (axisRead 3).contDiff)))))
  refine ⟨Ts,?_,?_⟩
  · intro z
    let ρ:=ε*axisRead 1 z
    let τ:=κ*axisRead 0 z
    have f0:axisRead 0 (F z)=ρ*Real.sinh τ:=rfl
    have f1:axisRead 1 (F z)=ρ*Real.cosh τ:=rfl
    have f2:axisRead 2 (F z)=y.1+ε*axisRead 2 z:=rfl
    have f3:axisRead 3 (F z)=y.2+ε*axisRead 3 z:=rfl
    apply PiLp.ext
    intro i
    fin_cases i <;>
      simp only [c30rTod6PhysicalNullRelabel,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.smulRight_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,f0,f1,f2,f3,
        c30rTod5LiftArmScreen,actualTwoRatioRindlerShape] <;>
      simp [eAxis,ρ,τ,Real.cosh_eq,Real.sinh_eq] <;> ring
  · intro z zr
    have time(w:E)(wr:0<axisRead 1 w):t (F w)=axisRead 0 w:=by
      change c30rTod5NativeFiniteRindlerClock κ 1
        (c30rTod5CanonicalTravelSlots (c30rTod5CanonicalTravelSlots.symm (c30rTod5NativeFiniteRindlerPoint (ε*axisRead 1 w) (κ*axisRead 0 w)
          (y.1+ε*axisRead 2 w,y.2+ε*axisRead 3 w))))=_
      rw [c30rTod5CanonicalTravelSlots.apply_symm_apply]
      simpa only [Real.log_one,add_zero] using
        (c30rTod5_the_true_unequal_normal_ratio_clock_reads_the_old_time_and_its_actual_full_regular_covector
          κ 1 (ε*axisRead 1 w) (axisRead 0 w) kp (mul_pos ep wr) _).1
    have zP:F z∈{q:E|0<axisRead 1 q+axisRead 0 q ∧ 0<axisRead 1 q-axisRead 0 q}:=by
      change 0<ε*axisRead 1 z*Real.cosh (κ*axisRead 0 z)+ε*axisRead 1 z*Real.sinh (κ*axisRead 0 z) ∧
        0<ε*axisRead 1 z*Real.cosh (κ*axisRead 0 z)-ε*axisRead 1 z*Real.sinh (κ*axisRead 0 z)
      rw [Real.cosh_eq,Real.sinh_eq,show
        ε*axisRead 1 z*((Real.exp (κ*axisRead 0 z)+Real.exp (-(κ*axisRead 0 z)))/2)+
        ε*axisRead 1 z*((Real.exp (κ*axisRead 0 z)-Real.exp (-(κ*axisRead 0 z)))/2)=
          ε*axisRead 1 z*Real.exp (κ*axisRead 0 z) by ring,
        show ε*axisRead 1 z*((Real.exp (κ*axisRead 0 z)+Real.exp (-(κ*axisRead 0 z)))/2)-
        ε*axisRead 1 z*((Real.exp (κ*axisRead 0 z)-Real.exp (-(κ*axisRead 0 z)))/2)=
          ε*axisRead 1 z*Real.exp (-(κ*axisRead 0 z)) by ring]
      exact ⟨mul_pos (mul_pos ep zr) (Real.exp_pos _),mul_pos (mul_pos ep zr) (Real.exp_pos _)⟩
    have a:0<axisRead 1 (F z)+axisRead 0 (F z):=zP.1
    have b:0<axisRead 1 (F z)-axisRead 0 (F z):=zP.2
    refine ⟨((isOpen_Ioi.preimage (axisRead 1).continuous).eventually_mem zr).mono (fun w h=>time w h),?_⟩
    change DifferentiableAt ℝ
      (fun q:E=>(Real.log (axisRead 1 q+axisRead 0 q)-Real.log (axisRead 1 q-axisRead 0 q)-2*Real.log 1)/(2*κ)) (F z)
    have da : DifferentiableAt ℝ (fun q:E=>axisRead 1 q+axisRead 0 q) (F z):=
      (axisRead 1).differentiableAt.add (axisRead 0).differentiableAt
    have db : DifferentiableAt ℝ (fun q:E=>axisRead 1 q-axisRead 0 q) (F z):=
      (axisRead 1).differentiableAt.sub (axisRead 0).differentiableAt
    have hn : DifferentiableAt ℝ
        (fun q:E=>Real.log (axisRead 1 q+axisRead 0 q)-Real.log (axisRead 1 q-axisRead 0 q)-2*Real.log 1)
        (F z):=((da.log a.ne').sub (db.log b.ne')).sub_const (2*Real.log 1)
    simpa only [div_eq_mul_inv] using hn.mul_const ((2*κ)⁻¹)

end
end EMClassification.Tod4
#print axioms EMClassification.Tod4.c30rTod5_the_true_signed_finite_zoom_reads_both_original_null_units_and_its_actual_regular_clock_on_the_whole_positive_ratio_room
